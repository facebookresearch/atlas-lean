# Mixture of probability measures

For weights `w : ι → ℝ≥0` on a finite type `ι` with
`∑ i, w i = 1` and probability measures `ν i` on a measurable space `X`, `mixture w hw ν` is the
probability measure `∑ i, w i • ν i`, which gives each set `s ⊆ X` the mass `∑ i, w i * ν i s`.

## Sources

- C. Villani, *Optimal transport, old and new* (lecture notes for the 2005 Saint-Flour Probability Summer School; title page dated June 13, 2008), Theorem 4.8, p. 59, which concerns the measures `∫ μ_θ λ(dθ)` obtained from a measurable family `θ ↦ μ_θ` of probability measures over a probability space `(Θ, λ)`; `mixture w hw ν` is the case where `Θ` is the finite type `ι` and `λ` gives each `i` the mass `w i`.
