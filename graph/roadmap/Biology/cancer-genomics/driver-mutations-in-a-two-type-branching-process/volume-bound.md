# Iterated volume bound

For `γ : ℝ`, `d : ℕ` and rates `c : ℕ → ℝ`,
`volumeBound γ d c 0 t = 1` and `volumeBound γ d c (j + 1) t` is the interval integral
`∫_0^t c_j · volumeBound γ d c j u · γ (t - u)^d du`.

## Sources

- J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*, arXiv:2001.01175 (2020), Section 3 (the recursion (3) for `v_k`) and proof of Proposition 15 (the bound on the mean volumes `m_k`).
