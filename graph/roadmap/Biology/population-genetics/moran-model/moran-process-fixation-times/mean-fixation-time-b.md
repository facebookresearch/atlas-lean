# Mean conditional fixation time of type B

For `N` individuals, relative fitness `r > 0` of
type A and `0 ≤ i < N` individuals of type A, the mean number of steps `t^0_i` until fixation
conditioned on fixation of B (absorption at `0`), defined as the mean conditional absorption time
`StochasticMatrix.condMeanAbsorptionTime` of the Moran chain `moranMatrix N hr` from `i` at the
state `0`, the tail sum `∑_{t ≥ 0} (1 - P^t(i, 0) / π)` with `π = lim_t P^t(i, 0)`; an index
`i > N` is read as `N`, and at `i = N`, where B is never fixed, the value is a junk value.
