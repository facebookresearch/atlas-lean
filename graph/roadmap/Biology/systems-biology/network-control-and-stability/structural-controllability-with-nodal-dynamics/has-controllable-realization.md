# Has Controllable Realization

The nodal network admits a controllable parameter realization with the fixed input
matrix `B`. Zeros of `A` and `p` are structural zeros, so they must remain zero in `A'`
and `p'`; other entries are independent free real parameters, allowed to vanish.
The existing `reachabilityMatrix` at horizon `N` is precisely the Kalman matrix
`[B, (A' - diag(p')) B, …, (A' - diag(p'))^(N-1) B]`.
