# Initial state of Peterson's ring election

Every process is active in its first phase,
with its initial value as `tid`, and has sent that value to its successor: the channel into each
process $k$ holds the initial value of the predecessor of $k$, and $n + 1$ messages have been
sent.

## Sources

- introduced here, for the basic algorithm of G. L. Peterson, "An O(n log n) unidirectional algorithm for the circular extrema problem", ACM Transactions on Programming Languages and Systems 4(4) (1982), 758–762, Section 2, in which all processes are initially active and each starts by sending its initial value.
