# Valid Schedule

A schedule is valid when every job it runs is already released.

`ValidSchedule jobs sched` holds when `sched t = some j` implies
`(jobs j).release ≤ t` for all slots `t` and jobs `j`. Idling (`none`) and
preemption (leaving a started job and resuming it later) are allowed.
