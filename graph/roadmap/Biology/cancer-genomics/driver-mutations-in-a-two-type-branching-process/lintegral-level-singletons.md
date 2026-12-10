# Expected singletons of the level model up to a level (Theorem 3)

Let `0 ≤ ν`, `0 < γ`
and natural `n ≥ 2` and `M`. On a measurable space `Ω` with a measure `μ`, let `N k` be measurable
`ℕ`-valued counts with `∫⁻ N k dμ = ν / γ`, and `R k i` measurable real variables with law
`conditionalFractionLaw 1 k`, with `N k` and `R k i` independent for all `k, i`. Then the expected
number of mutations of the levels `k ≤ M` carried by exactly one of `n` sample points, with
`bernsteinPolynomial ℝ n 1` evaluated at `R k i`,
`∫⁻ ∑_{k ≤ M} ∑_{i < N k} n R_{k,i} (1 - R_{k,i})^(n - 1) dμ`, is `(ν / γ) singletonSum n M`.

## Sources

- R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 1.1, Theorem 3 (with `M = N γ`), and its proof in Section 2.
