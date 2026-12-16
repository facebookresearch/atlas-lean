# Threshold-delay COVID-19 model: infectious ratio

`k = (μ + d + δ₁ + d_S) / (μ + d + d_S)`. For admissible parameters, an equilibrium with `A > 0`
has `I_u = δ₁ A / (μ + d + d_S)` (`isEquilibrium_iff`), that is, `A + I_u = k A`.

## Sources

- R. Qesmi and A. Hammoumi, "Lifting lockdown control measure assessment: from finite- to infinite-dimensional epidemic models for Covid-19", Infosys Science Foundation Series, Springer (2021), 159–190, doi:10.1007/978-981-16-2450-6_9 (arXiv:2012.05998, Section 1.7.2, "Equilibria").
