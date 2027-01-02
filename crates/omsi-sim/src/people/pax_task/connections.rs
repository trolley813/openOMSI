use super::*;

const CORNER_REACHED: f64 = 0.1;
/// How much room a planned way leaves beside a bus, and how close in front of the bus they got
/// off nobody crosses the road.
const ROOM: f64 = 0.1;
const IN_FRONT: f64 = 4.0;

/// The next corner of the shortest way round the buses between somebody changing to another stop
/// and that stop, and the bus it belongs to.
fn way_round(
    from: DVec2,
    to: DVec2,
    left: Option<BusId>,
    buses: &[BusNow],
) -> Option<(BusId, DVec2)> {
    let bodies: Vec<Body> = buses
        .iter()
        .filter(|b| (b.pos.truncate() - from).length() < 200.0)
        .map(|b| Body::new(b, to, left))
        .collect();
    let mut met: Vec<&Body> = bodies
        .iter()
        .filter(|b| b.blocks.iter().any(|k| k.near(from, b.seen_from)))
        .filter(|b| !b.free(from, to, 0.0))
        .collect();
    loop {
        let way = shortest(from, to, &met)?;
        let other = bodies.iter().find(|b| {
            !met.iter().any(|m| m.id == b.id)
                && (way.windows(2)).any(|w| !b.free(w[0].1, w[1].1, 0.0))
        });
        match other {
            Some(b) => met.push(b),
            None => return way.get(1).filter(|w| w.1 != to).copied(),
        }
    }
}

/// A bus and its rear sections as something to walk round, and the line through their middles.
struct Body {
    id: BusId,
    blocks: Vec<Block>,
    line: Vec<DVec2>,
    seen_from: f64,
}

impl Body {
    fn new(bus: &BusNow, to: DVec2, left: Option<BusId>) -> Self {
        let blocks = bus.blocks();
        let mut line: Vec<DVec2> = blocks.iter().map(|b| b.center).collect();
        let first = &blocks[0];
        if left == Some(bus.id) && first.local(to).x.abs() > first.half.x {
            line.insert(0, first.world(DVec2::new(0.0, first.half.y + IN_FRONT)));
        }
        Self {
            id: bus.id,
            line,
            blocks,
            seen_from: if bus.speed.abs() < 0.1 { 30.0 } else { 3.0 },
        }
    }

    fn free(&self, p: DVec2, q: DVec2, room: f64) -> bool {
        !self.blocks.iter().any(|b| crosses(b, p, q, room))
            && !(self.line.windows(2)).any(|l| segments_cross(p, q, l[0], l[1]))
    }
}

/// The shortest way from `from` to `to` along the corners of `met`, both ends included.
fn shortest(from: DVec2, to: DVec2, met: &[&Body]) -> Option<Vec<(BusId, DVec2)>> {
    let (first, ends) = (met.first()?, [from, to]);
    let mut at: Vec<(BusId, DVec2)> = ends.map(|p| (first.id, p)).to_vec();
    for m in met {
        for b in &m.blocks {
            let (x, y) = (b.half.x + 0.5, b.half.y + 0.8);
            let corners = [(x, y), (-x, y), (x, -y), (-x, -y)];
            at.extend(corners.map(|(x, y)| (m.id, b.world(DVec2::new(x, y)))));
        }
    }
    let covered = |p: DVec2| (met.iter().flat_map(|m| &m.blocks)).any(|b| inside(b, p, ROOM));
    let mut open: Vec<usize> = (0..at.len())
        .filter(|&k| k < 2 || !covered(at[k].1))
        .collect();
    let mut far = vec![f64::INFINITY; at.len()];
    let mut before = vec![0; at.len()];
    far[0] = 0.0;
    while let Some(k) = (0..open.len()).min_by(|a, b| far[open[*a]].total_cmp(&far[open[*b]])) {
        let p = open.swap_remove(k);
        if p == 1 || !far[p].is_finite() {
            break;
        }
        let room = if p == 0 { 0.0 } else { ROOM };
        for &q in &open {
            let d = far[p] + at[p].1.distance(at[q].1);
            if d < far[q] && met.iter().all(|m| m.free(at[p].1, at[q].1, room)) {
                (far[q], before[q]) = (d, p);
            }
        }
    }
    far[1].is_finite().then(|| {
        let mut way: Vec<_> = std::iter::successors(Some(1), |&k| (k != 0).then(|| before[k]))
            .map(|k| at[k])
            .collect();
        way.reverse();
        way
    })
}

fn inside(b: &Block, p: DVec2, room: f64) -> bool {
    let p = b.local(p);
    p.x.abs() < b.half.x + room && p.y.abs() < b.half.y + 0.3 + room
}

/// Whether the straight way from `p` to `q` goes through `b`. An end inside it lies at its side:
/// a door's point does, and so does a stop a bus stands on.
fn crosses(b: &Block, p: DVec2, q: DVec2, room: f64) -> bool {
    let (p, q) = (b.local(p), b.local(q));
    let mut half = b.half + DVec2::new(room, 0.3 + room);
    for end in [p.abs(), q.abs()] {
        let deep = half - end;
        if deep.x > 0.0 && deep.y > 0.0 {
            if deep.x < deep.y {
                half.x = (end.x - 0.05).max(0.0);
            } else {
                half.y = (end.y - 0.05).max(0.0);
            }
        }
    }
    let (mut from, mut to) = (0.0f64, 1.0f64);
    for (p, d, half) in [(p.x, q.x - p.x, half.x), (p.y, q.y - p.y, half.y)] {
        if d.abs() < 1e-9 {
            if p.abs() >= half {
                return false;
            }
            continue;
        }
        let (a, b) = ((-half - p) / d, (half - p) / d);
        (from, to) = (from.max(a.min(b)), to.min(a.max(b)));
    }
    from < to
}

impl PeopleSim {
    /// The first place on the way of somebody changing to another stop, kept until they are
    /// there: two buses in a queue would send them to and fro.
    pub(in crate::people) fn round_a_bus(
        &mut self,
        i: usize,
        target: DVec3,
        buses: &[BusNow],
    ) -> Option<DVec2> {
        let p = self.pax_mut(i)?;
        let outside = p.st == 1 && p.inside.is_none() && !p.target_bus;
        if !outside || p.transfer_from.is_none() || p.task != Task::WalkingToBusstop {
            return None;
        }
        let from = p.pos.truncate();
        let stands = |id| buses.iter().any(|b| b.id == id && b.speed.abs() < 0.1);
        p.round = p
            .round
            .filter(|(id, at)| at.distance(from) > CORNER_REACHED && stands(*id))
            .or_else(|| way_round(from, target.truncate(), p.transfer_from, buses));
        p.round.map(|(_, at)| at)
    }

    pub(super) fn try_connection(
        &mut self,
        i: usize,
        at: DVec3,
        heading: f64,
        from_stop: Option<i64>,
        from_bus: BusId,
        buses: &[BusNow],
        bus_ix: &HashMap<BusId, usize>,
        world: &dyn World,
    ) -> bool {
        let percent = self.transfer_percent;
        if percent <= 0.0 || !percent.is_finite() || from_stop.is_none() {
            return false;
        }
        let count = self.pax(i).map_or(0, |p| p.transfer_count);
        if count >= 2 {
            return false;
        }
        if self.rand_f() * 100.0 >= percent.clamp(0.0, 100.0) as f64 {
            if from_bus == BusId::Player {
                log::debug!("Passenger connection: chance_percent={percent:.0} outcome=not_drawn");
            }
            return false;
        }
        let mut candidates: Vec<_> =
            self.stops
                .iter()
                .filter_map(|(id, s)| {
                    if (s.pos.z - at.z).abs() > 2.0 || (s.pos - at).length_squared() > 80.0 * 80.0 {
                        return None;
                    }
                    // Check cheaper service availability before sampling up to 40 ground
                    // positions and tracing a collision ray at a busy interchange.
                    let serves = |bn: &BusNow, dest: &str, terms: &HashSet<String>| {
                        !matches!(bn.takes, Takes::Nobody)
                            && !bn.route.as_ref().is_some_and(|r| r.is_last_stop(s))
                            && bn.terminus.as_deref().is_some_and(|term| {
                                fit(*id, s, Some(dest), terms, term, &bn.takes)
                                    .or_else(|| {
                                        bn.route.as_ref().and_then(|r| r.takes_waiting_for(terms))
                                    })
                                    .is_some()
                            })
                    };
                    let mut choices = Vec::new();
                    for (dest, weight) in &s.dests {
                        if !weight.is_finite() || *weight <= 0. || s.is_named(dest) {
                            continue;
                        }
                        let Some(line) = s.lines.iter().position(|(name, terms)| {
                            name.trim() == dest.trim() && !terms.is_empty()
                        }) else {
                            continue;
                        };
                        let terms = &s.lines[line].1;
                        let ready = s.buses.iter().any(|(b, in_box)| {
                            *b != from_bus
                                && *in_box
                                && bus_ix.get(b).is_some_and(|k| {
                                    let bn = &buses[*k];
                                    bn.speed.abs() < 1.
                                        && bn.entry_open.iter().any(|o| *o)
                                        && serves(bn, dest, terms)
                                })
                        });
                        // A connection can wait at the very same pole for ANOTHER service.
                        // At a route's terminus it must not queue for the bus just left.
                        if Some(*id) == from_stop && !ready {
                            let other_service = bus_ix.get(&from_bus).is_some_and(|k| {
                                let origin = &buses[*k];
                                !origin
                                    .terminus
                                    .as_deref()
                                    .is_some_and(|t| terms.contains(t.trim()))
                                    && !origin
                                        .route
                                        .as_ref()
                                        .is_some_and(|r| r.takes_waiting_for(terms).is_some())
                            });
                            if !other_service {
                                continue;
                            }
                        }
                        if !ready
                            && !self.due_dests.as_ref().is_some_and(|d| {
                                d.get(id).is_some_and(|set| set.contains(dest.trim()))
                            })
                        {
                            continue;
                        }
                        choices.push((dest.clone(), line, f64::from(*weight), ready));
                    }
                    if choices.is_empty() {
                        return None;
                    }
                    if !connection_walkable(at, s.gather, |x, y, z| world.walk_height_near(x, y, z))
                    {
                        return None;
                    }
                    if world.collision().ray_blocked(
                        at + DVec3::Z * 0.9,
                        s.gather + DVec3::Z * 0.9,
                        0.1,
                        0.6,
                    ) {
                        return None;
                    }
                    let ready = choices.iter().any(|c| c.3);
                    if ready {
                        choices.retain(|c| c.3);
                    }
                    Some((*id, ready, (s.pos - at).length_squared(), choices))
                })
                .collect();
        candidates.sort_by(|a, b| {
            b.1.cmp(&a.1)
                .then_with(|| a.2.total_cmp(&b.2))
                .then_with(|| a.0.cmp(&b.0))
        });
        if let Some((stop, ready, _, choices)) = candidates.into_iter().next() {
            // The percentage was already drawn. Unlike ordinary street spawning,
            // selecting an onward destination must not draw "no bus journey" again
            // when this map's destination weights add up to less than one.
            let total: f64 = choices.iter().map(|c| c.2).sum();
            let mut roll = self.rand_f() * total;
            let mut selected = &choices[choices.len() - 1];
            for choice in &choices {
                roll -= choice.2;
                if roll < 0. {
                    selected = choice;
                    break;
                }
            }
            let (dest, line, _, _) = selected;
            let walk = self.pax(i).map_or(1.1, |p| p.walk_speed);
            let mut next = Pax::new(walk, self.rand_f());
            next.stop = Some(stop);
            next.dest = Some(dest.clone());
            next.line = Some(*line);
            next.pos = at;
            next.yaw = heading.to_radians();
            next.transfer_from = Some(from_bus);
            next.transfer_count = count + 1;
            let p = &mut self.people[i];
            p.position = at;
            p.heading = heading;
            p.place = Place::Ground;
            p.interior = 0.0;
            p.vel = DVec2::ZERO;
            p.t_state = 0.0;
            p.state = State::Pax(Box::new(next));
            self.set_task(i, Task::WalkingToBusstop, buses, bus_ix, world);
            if from_bus == BusId::Player {
                log::debug!(
                    "Passenger connection: chance_percent={percent:.0} outcome=walking from_stop={from_stop:?} to_stop={stop} destination={dest:?} bus_ready={ready}"
                );
            }
            return true;
        }
        if from_bus == BusId::Player {
            log::debug!(
                "Passenger connection: chance_percent={percent:.0} outcome=no_reachable_onward_service from_stop={from_stop:?}"
            );
        }
        false
    }
}
