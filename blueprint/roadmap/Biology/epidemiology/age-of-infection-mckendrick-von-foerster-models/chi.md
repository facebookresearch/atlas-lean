# Threshold-delay COVID-19 model: endemic equilibrium function

`χ(y) = π_S α e^{-η ν(y)} (μ + d + δ₁ + d_S) / (α k y / N + d_S)` with `ν(y) = τ(k y)`. For
admissible parameters: given `A > 0`, there is an equilibrium with this `A` exactly when
`χ(A) = κ` (`isEquilibrium_iff`); `χ(0) = R_c κ` (`chi_zero`); `χ(y) → 0` as `y → ∞`
(`tendsto_chi_atTop`); and `χ'(y)` has the sign of `-W(y)` for `y ≥ 0` (`hasDerivAt_chi`).

## Sources

- R. Qesmi and A. Hammoumi, "Lifting lockdown control measure assessment: from finite- to infinite-dimensional epidemic models for Covid-19", Infosys Science Foundation Series, Springer (2021), 159–190, doi:10.1007/978-981-16-2450-6_9 (arXiv:2012.05998, Section 1.7.2, "Equilibria").
