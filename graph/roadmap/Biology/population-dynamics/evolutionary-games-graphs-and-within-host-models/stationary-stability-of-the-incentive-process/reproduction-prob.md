# Reproduction Prob

The **incentive-proportionate reproduction weights** of an incentive `φ` and a matrix `M` at
`x`: `p_i(x) = ∑_k φ_k(x) M_{ki} / ∑_k φ_k(x)`, with `p(x) = 0` when `∑_k φ_k(x) = 0`. When the
entries of `φ(x)` are nonnegative with a positive sum and the rows of `M` are probability vectors,
`p(x)` is a probability vector: the distribution of the type of the offspring when the parent has
type `k` with probability proportional to `φ_k(x)` and a parent of type `k` has an offspring of
type `i` with probability `M_{ki}`.

## Sources

- introduced here, for the incentive-proportionate selection probabilities of M. Harper and D. Fryer, "Stationary stability for evolutionary dynamics in finite populations", Entropy 18 (2016) 316, https://doi.org/10.3390/e18090316; numbering of arXiv:1311.0941v3 (the version read), Section 2.1, Eq. (1), stated there for an incentive that is positive at the interior states and a mutation matrix with entries in `[0, 1]`, which may depend on the state.
