# The suspect-forwarding protocol

For a set `s` of processes, `forwarding s` is the
protocol, on the complete network of the processes `P` with self-loops, whose process states and
messages are sets of processes; the state of a process is its output, initially empty. In a
computation event a process keeps its output and sends `s` to every process, itself included. When
a process receives one message `S` from a process `q`, its output becomes `(output ∪ S) \ {q}` and
it sends nothing; when it receives several messages at once, which a run never does, it makes this
update for each of them in turn, in some fixed order.

## Sources

- introduced here, for the reduction algorithm of T. D. Chandra and S. Toueg, *Unreliable failure detectors for reliable distributed systems*, Journal of the ACM 43(2):225–267, 1996, Section 3, Figure 3, which is stated there with a Task 1 that queries the local failure detector module and then sends the set it returns to all processes, and a Task 2 that receives one message at a time.
