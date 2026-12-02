# Makespan

Project makespan read from the forward run at the sink: the longest source-to-sink path
weight (`makespan_exists`), `none` when the sink is unreachable. It lower-bounds the sink time of
every feasible schedule (`makespan_le_completion`). When the forward run succeeds, `t` is
reachable from `s`, the project is covered and durations are nonnegative, it is the earliest
feasible sink time (`earliestSchedule_feasible`); these hypotheses are sufficient, not necessary.
Without coverage an occurrence off every source-to-sink path can force a later sink. It is not the
largest machine load that the list-scheduling `Cslib.Algorithms.Lean.Scheduling.makespan`
measures. (`C5`)
