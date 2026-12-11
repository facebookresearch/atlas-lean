# Cis QTL permutation beta adjustment

Cis-QTL permutation adjustment and the beta approximation of permutation minima. For a
nominal test with values in `[0, 1]`, the observed minimum `p_n` (identity permutation) and the
permutation minima `p_j` lie in `[0, 1]`. With `r` the number of the first `R` permutation minima
at most `p_n`, the direct permutation p-value of the negated minimum is `p_d = (r + 1)/(R + 1)`, so
`p_d ≥ 1/(R + 1)`. The adaptive stop `t` satisfies `t ≤ M`, at most `B` of the first `t` minima are
at most `p_n`, either `t = M` or exactly `B` are, and no earlier `s < t` reaches `M` or `B`; the
adaptive p-value is `(r_t + 1)/(t + 1)`, with `r_t` the number of the first `t` minima at most
`p_n`. Ties count as extreme; Ongen et al. (Sections 2.3–2.4) count only null correlations stronger
than the observed one. Permuting the phenotype alone preserves the fixed genotypes and their LD.

For `L` jointly independent `Uniform[0, 1]` p-values, the minimum has law `Beta(1, L)`, with
`Pr(min ≤ q) = 1 - (1 - q)^L` for `q ∈ [0, 1]`. Let `θ` be a supplied pair with positive shapes that
maximises the beta log-likelihood of the `R` permutation minima, all in `(0, 1)`. Then that
log-likelihood equals `∑ⱼ log f_θ(p_j)`, with `f_θ` the `Beta(θ₁, θ₂)` density and
`B(θ₁, θ₂) = Γ(θ₁) Γ(θ₂)/Γ(θ₁ + θ₂)`, and the beta-adjusted value `p_b = Pr(U ≤ p_n)` for
`U ~ Beta(θ₁, θ₂)` lies in `[0, 1]`. For positive shapes and every `ε > 0`, some observation in
`(0, 1)` has adjusted value below `ε/(R + 1)`, so `p_b` can fall far below the floor `1/(R + 1)`.
If `U` has law `Beta(θ₁, θ₂)`, then `p_b(U)` is uniform on `[0, 1]`. Existence of a maximiser is not
asserted.

## Sources

- H. Ongen, A. Buil, A. A. Brown et al., "Fast and efficient QTL mapper for thousands of molecular phenotypes", Bioinformatics 32(10) (2016), 1479–1485 (published online 26 December 2015), Sections 2.2–2.6 (Equations 1–5) and 3, https://doi.org/10.1093/bioinformatics/btv722.
