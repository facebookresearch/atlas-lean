# Runs of suspect forwarding

For a failure pattern `F` and a failure detector history `H`,
the configurations `C t` and the events `e t` at the ticks `t ∈ ℕ` form a run of suspect forwarding
when:

1. every output and every channel of `C 0` is empty;
2. at each tick `t` either no process takes a step, `e t` is `none` and `C (t + 1) = C t`, or a
   process `p` that has not crashed by `t` takes a step `e t = some ev` that receives at most one
   message and takes `C t` to `C (t + 1)` as a transition of `forwarding (H p t)`, so that a
   computation event of `p` sends the set its failure detector module returns at `t`;
3. every correct process takes infinitely many computation events;
4. every message in transit from a correct process to a correct process is received later: if the
   set `S` is in the channel from `q` to `r` at a tick, then an event of `r` at that tick or later
   receives `S` from `q`.

Messages from a process that crashes need not be received.

## Sources

- introduced here, for the runs of T. D. Chandra and S. Toueg, *Unreliable failure detectors for reliable distributed systems*, Journal of the ACM 43(2):225–267, 1996, Section 2.5, which are stated there as tuples of a failure pattern, a failure detector history, an initial configuration, a sequence of steps and their increasing times, in which each step receives at most one message, queries the local failure detector module and sends at most one message, a process takes no step after it crashes, and every correct process takes infinitely many steps and receives every message sent to it.
