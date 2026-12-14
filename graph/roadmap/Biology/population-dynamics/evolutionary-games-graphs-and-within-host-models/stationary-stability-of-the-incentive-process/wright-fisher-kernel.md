# Wright Fisher Kernel

The **Wright–Fisher kernel** with reproduction weights `p` on the population states with `N`
individuals: from the state `a`, the state `b` gets the multinomial weight
`N! / ∏_i b_i! · ∏_i p_i(a / N) ^ b_i` when `∑_i b_i = N`, and `0` otherwise
(`ProbabilityTheory.multinomialReal`). When `p(a / N)` is a probability vector, these are the
probabilities of the type counts of `N` independent draws from `p(a / N)`.

## Sources

- introduced here, for the Wright–Fisher process of M. Harper and D. Fryer, "Stationary stability for evolutionary dynamics in finite populations", Entropy 18 (2016) 316, https://doi.org/10.3390/e18090316; numbering of arXiv:1311.0941v3 (the version read), Section 2.2, Eq. (3), stated there for the incentive-proportionate selection probabilities of Eq. (1).
