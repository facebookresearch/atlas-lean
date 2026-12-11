# Equilibria of the delayed HIV/AIDS model are determined by their infected level

Let the
parameters be admissible (`Params.Admissible`) and `i ≥ 0`. Then `(s₀, s₁, s₂, z, i)` is an
equilibrium (`Params.IsEquilibrium`) if and only if `s₀ = B / (μ + b₀ i)`,
`sⱼ = q γⱼ i B / (η (μ + βⱼ i) (μ + b₀ i))` for `j = 1, 2`, `z = q i / η`, and either `i = 0` or
`G(i) = μ + d` (`Params.eqS₀`, `Params.eqS₁`, `Params.eqS₂`, `Params.eqZ`, `Params.G`).

## Sources

- D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, equations (1.6), (1.9) and (1.10), and Section 4, after (4.1).
