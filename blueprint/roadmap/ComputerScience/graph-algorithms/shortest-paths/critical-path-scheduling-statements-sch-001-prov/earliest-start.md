# Earliest Start

Raw output of the forward run at `v`, negated back to durations: the longest `s`-to-`v`
path weight (`earliestStart_spec`), `none` off the forward reachable set. Where it is defined,
every feasible schedule puts `v` no earlier (`feasible_dominates_earliest`). When the forward run
succeeds, `t` is reachable from `s`, the project is covered and durations are nonnegative, then
for each model event `v` the returned value is the earliest feasible time at `v`
(`earliestSchedule_feasible`); these hypotheses are sufficient, not necessary. Off the model
events feasibility constrains no time, so a vertex there has no earliest feasible time. (`C3`)
