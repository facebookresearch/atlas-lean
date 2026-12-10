# Independent list schedules as start times

On `m > 0` machines, let `σ` be the output of
`Scheduling.listSchedule m ps` for a list `ps` of positive durations. Index jobs by their machine
and position in `σ`, so that equal durations still represent distinct jobs. With no precedence
edges, these jobs form a feasible precedence schedule: an occurrence starts at the sum of the
earlier durations on its machine. Empty lists contribute no jobs. This translates the assignment
only; it does not assert a bound or greediness.
