# Completes

`Completes jobs sched j` holds when job `j` receives its full processing:
some `t` has `(jobs j).processing ≤ servedBefore sched j t`.

This is the hypothesis selecting schedules whose `completionTime` values are
genuine (attaining the processing requirement) rather than the `0` default.
