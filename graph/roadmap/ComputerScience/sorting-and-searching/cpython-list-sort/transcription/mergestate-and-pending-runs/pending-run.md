# Pending Run

One active pending run. `base` is an index into `MergeState.data`.
A freshly pushed run has no initialized power, which is represented by
`none`; `found_new_run` stores it when it processes the run's successor. A
run produced by `merge_at` keeps the left run's power, even when it is the
newest run.
