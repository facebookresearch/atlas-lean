# The failure detector emulated by suspect forwarding

For a failure detector `D`,
`emulated D` is the failure detector whose histories for a failure pattern `F` are the output
histories of the runs of suspect forwarding for `F` and some history of `D` for `F`: for each such
run, the history that gives, at each process and tick, the output of that process at that tick in
that run.

## Sources

- introduced here, for the emulated failure detector of T. D. Chandra and S. Toueg, *Unreliable failure detectors for reliable distributed systems*, Journal of the ACM 43(2):225–267, 1996, Section 2.6, which is stated there for any reduction algorithm, whose variable `output_p` emulates the output of the new detector at `p`: the algorithm transforms `D` into `D'` if the output history of each of its runs is a history of `D'` for the run's failure pattern.
