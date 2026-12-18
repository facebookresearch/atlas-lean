# Threshold-delay COVID-19 model: equilibria

`(S, A, I)` is an equilibrium of the
threshold-delay model: the right-hand sides of `IsSolution` vanish at the constant state,
`π_S - α S (A + I) / N - d_S S = 0`, `α e^{-η τ(A + I)} S (A + I) / N - (δ + d_S) A = 0` and
`δ₁ A - (μ + d + d_S) I = 0`. These are the constant solutions (`isSolution_const_iff`); an
equilibrium with `A > 0` is endemic.

## Sources

- R. Qesmi and A. Hammoumi, "Lifting lockdown control measure assessment: from finite- to infinite-dimensional epidemic models for Covid-19", Infosys Science Foundation Series, Springer (2021), 159–190, doi:10.1007/978-981-16-2450-6_9 (arXiv:2012.05998, Section 1.7.2, "Equilibria").
