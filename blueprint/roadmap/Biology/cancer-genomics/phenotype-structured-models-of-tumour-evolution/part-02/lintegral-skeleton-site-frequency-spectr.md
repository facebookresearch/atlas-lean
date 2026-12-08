# The expected fixed-time skeleton spectrum

**The expected fixed-time skeleton spectrum** (Gunnarsson–Leder–Foo, Proposition 1(1),
eq. (12)). Let `P` be birth–death parameters (`0 ≤ d₀ < r₀`, `λ₀ = r₀ - d₀`, `q₀ = λ₀ / r₀`), let
`μ` be a probability law on `ℕ` for the number of new mutations of each daughter cell, with mean
`∫ n dμ = w / 2`, and let `t̃_N = log N / λ₀`. For all `N, j ≥ 1`, the expected number of
mutations carried by exactly `j` skeleton cells (cells whose clone never dies out) at time `t̃_N`,
conditioned on the non-extinction event `Ω∞`, is
`E[S̃_j(t̃_N) | Ω∞] = (w / q₀) N ∫₀^{1-1/N} (1 - y) y^{j-1} dy`, which equals
`(w / q₀) N (1 - 1/N)^j (1 / (j (j+1)) + (1/N) (1 / (j+1)))` (`skeletonSpectrumIntegral_eq`).

## Sources

- E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Proposition 1(1), eq. (12), and Appendix A.
