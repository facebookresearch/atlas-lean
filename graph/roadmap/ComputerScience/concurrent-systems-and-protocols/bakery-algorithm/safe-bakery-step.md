# One step of the bakery algorithm over safe registers

In state $s$, the step with label
$\ell$ gives the process `ℓ.proc` the new local part. The read steps `readEnd`, `l2Busy`,
`l2Free`, `l3Wait` and `l3Pass` return the stored value when the read overlapped no write, and any
value otherwise. A failure (`fail`) starts writes of zero to both registers of the process, and
its recovery (`recover`) ends them and returns the process to its noncritical section.

## Sources

- introduced here, for the program and the failures of L. Lamport, *A New Solution of Dijkstra's Concurrent Programming Problem*, Comm. ACM 17(8), 1974, 453–455, p. 454, which are stated there for reads that may return any value when they overlap a write, and for a failed processor that goes to its noncritical section, whose memory may return arbitrary values for a period and then zero.
