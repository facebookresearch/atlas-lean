# The expected fixed-time spectrum of the whole tumour

**The expected fixed-time spectrum of the whole tumour** (Gunnarsson–Leder–Foo,
Proposition 2(1), eq. (20)). Let `P` be birth–death parameters (`0 ≤ d₀ < r₀`, `p₀ = d₀ / r₀`,
`q₀ = 1 - p₀`), let `μ` be a probability law on `ℕ` for the number of new mutations of each daughter
cell, with mean `∫ n dμ = w / 2`, and let `t_N = log (q₀ N + p₀) / λ₀`. For all `N, j ≥ 1`, the
expected number of mutations carried by exactly `j` cells at time `t_N`, conditioned on
`Z₀(t_N) > 0` (the event `Survives 1 r₀ d₀ t_N`, `zero_lt_population_iff`), is
`E[S_j(t_N) | Z₀(t_N) > 0] = w N ∫₀^{1-1/N} (1 - y) y^{j-1} / (1 - p₀ y) dy`. As `N → ∞` the right
side is asymptotic to `w N ∑_{k ≥ 0} p₀^k / ((j+k) (j+k+1))` (`isEquivalent_totalSpectrum`).

## Sources

- E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Proposition 2(1), eqs. (20) and (21), and Appendix B.
