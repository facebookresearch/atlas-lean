# Dirichlet–multinomial marginal likelihood

For Dirichlet parameters `α : ι → ℝ` and
category counts `c : ι → ℕ` with total `n = ∑ᵢ cᵢ`, the real number
`Γ(∑ᵢ αᵢ) / Γ(∑ᵢ αᵢ + n) · ∏ᵢ Γ(αᵢ + cᵢ) / Γ(αᵢ)`.
For positive parameters it is the integral of the likelihood `∏ᵢ θᵢ ^ cᵢ` of an ordered sample
with counts `c` against `Dir(α)` (`lintegral_prod_pow_dirichletMeasure`).

## Sources

- L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633, <https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model", equation (2), the case of 20 categories and `αᵢ = λ`.
