# The expected fixed-size spectrum of the whole tumour

**The expected fixed-size spectrum of the whole tumour** (Gunnarsson–Leder–Foo,
Proposition 2(2), eq. (22)). Let `P` be birth–death parameters (`0 ≤ d₀ < r₀`, `p₀ = d₀ / r₀`,
`q₀ = 1 - p₀`), let `μ` be a probability law on `ℕ` for the number of new mutations of each
daughter cell, with mean `∫ n dμ = w / 2`, and let `τ_N = inf {t ≥ 0 | Z₀(t) = N}`. For `N ≥ 2`
and `1 ≤ j ≤ N`, the expected number of mutations carried by exactly `j` cells at time `τ_N`,
conditioned on `τ_N < ∞`, is
`E[S_j(τ_N) | τ_N < ∞] = (w / q₀) ∑_{k=1}^{N-1} (1 - p₀^{N-k}) h^{(j,N-j)}_{(1,k)}`, where
`h^{(j,N-j)} = absorptionProb N p₀ j (N - j)` is the unique solution on
`S_N = {(ℓ, m) | ℓ + m ≤ N}` of the harmonic system (23) with the boundary conditions (52)
(`IsFixedSizeHarmonic`, `eq_absorptionProb`). Without cell death (`d₀ = 0`, so `p₀ = 0` and
`q₀ = 1`) the right side is `w N / (j (j+1))` for `1 ≤ j ≤ N - 1` (`fixedSizeSpectrum_zero`).

## Sources

- E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Proposition 2(2), eqs. (22) and (23), and Appendix B, eq. (52).
