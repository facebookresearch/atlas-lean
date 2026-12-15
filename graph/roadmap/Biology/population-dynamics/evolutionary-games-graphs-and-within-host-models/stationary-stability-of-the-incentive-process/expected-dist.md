# Expected Dist

The **one-step mean of the population distribution** under a kernel `T` on the population
states with `N` individuals: `E(a)_i = ∑_b (b_i / N) T(a, b)`, the sum over the states `b` with `N`
individuals, with `E(a) = 0` when `N = 0`. When `T(a, ·)` is a probability distribution on these
states, `E(a)` is the expected population distribution after one step.

## Sources

- introduced here, for the expected distribution of M. Harper and D. Fryer, "Stationary stability for evolutionary dynamics in finite populations", Entropy 18 (2016) 316, https://doi.org/10.3390/e18090316; numbering of arXiv:1311.0941v3 (the version read), Section 3, stated there for the incentive process, as a sum over the states adjacent to `a`.
