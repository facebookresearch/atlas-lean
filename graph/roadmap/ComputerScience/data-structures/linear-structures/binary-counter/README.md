# Binary counter

- [Binary counter increment](increment.md)
- [Increment adds one with wraparound](increment-value.md)
- [Exact cost of an increment](increment-time.md)
- [Increment costs at most the width](increment-time-le.md)
- [Running the binary counter](run.md)
- [Running zero increments](run-zero.md)
- [One more increment](run-ret-succ.md)
- [Cost recurrence for the binary counter run](run-time-succ.md)
- [Counter value after successive increments](run-value.md)
- [Flip counts of the individual bits](run-bit-flips.md)
- [Incrementing the all-ones counter costs the full width](increment-time-replicate-true.md)
- [Exact cost of increments from zero](run-time-eq.md)
- [Aggregate cost bound for the binary counter](run-time-lt.md)
- [Lower bound on the cost of increments from zero](run-time-ge.md)
- [Resetting a binary counter](reset.md)
- [Reset returns the all-false counter](reset-to-list.md)
- [Reset yields the value zero](reset-value.md)
- [Cost of resetting a binary counter](reset-time.md)
- [Reset cost is the Hamming distance](reset-time-changes.md)
- [Reset costs at most the width](reset-time-le.md)
- [Resetting a width-zero counter costs nothing](reset-time-zero-width.md)
- [Resetting the all-false counter costs nothing](reset-time-replicate-false.md)
- [Reset is idempotent](reset-ret-idempotent.md)
- [A second reset costs nothing](reset-time-after-reset.md)
- [Potential identity for reset](reset-potential.md)

## Related topics

- [Amortized analysis](../../amortized-persistent-and-concurrent-structures/amortized-analysis/README.md): its amortized increment cost is an instance of the potential method.
