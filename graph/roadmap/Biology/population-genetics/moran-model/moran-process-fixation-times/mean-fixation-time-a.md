# Mean conditional fixation time of type A

For `N` individuals, relative fitness `r > 0` of
type A and `0 < i ≤ N` individuals of type A, the mean number of steps `t^N_i` until fixation
conditioned on fixation of A, defined as the mean conditional absorption time
`StochasticMatrix.condMeanAbsorptionTime` of the Moran chain `moranMatrix N hr` from `i` at the
state `N`, the tail sum `∑_{t ≥ 0} (1 - P^t(i, N) / π)` with `π = lim_t P^t(i, N)`; an index
`i > N` is read as `N`, and at `i = 0`, where A is never fixed, the value is a junk value.
