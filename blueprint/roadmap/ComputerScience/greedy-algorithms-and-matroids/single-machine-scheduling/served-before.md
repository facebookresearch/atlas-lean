# Served Before

Number of slots `s < t` in which schedule `sched` runs job `j`.

Counts the slots of `Finset.range t` where `sched` outputs `some j`, so the
count depends only on the strict prefix of the schedule before `t`. With no earlier
service (e.g. in a valid schedule), taking `r = (jobs j).release` and
`p = (jobs j).processing`, a job `j` run on slots `[r, r + p)` has served count `p` at time
`r + p`; unconditionally, the served count increases by `p` across that block.
The count depends only on the schedule, not on the job data.
