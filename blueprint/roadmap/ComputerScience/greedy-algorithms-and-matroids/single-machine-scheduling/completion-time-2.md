# Completion Time

Completion time of job `j`: the least `t` with
`(jobs j).processing ≤ servedBefore sched j t`.

Defined noncomputably via `Nat.find` under a classical case split on whether
the job ever completes. Jobs that never complete default to `0`; see
`Completes` for the predicate selecting jobs that really finish. With no earlier
service (e.g. in a valid schedule), taking `r = (jobs j).release` and `p = (jobs j).processing`,
a job run on slots `[r, r + p)` completes at `r + p`, giving flow `p`.
