# Threshold-delay COVID-19 model: local asymptotic stability

The equilibrium `(S, A, I)`
is locally asymptotically stable for the threshold-delay model: it is Lyapunov stable
(`IsStable`), and there is `δ > 0` such that every solution (`IsSolution`) whose history on
`(-∞, 0]` stays within `δ` of `(S, A, I)` in each component converges to it as `t → ∞`
(`MathlibExt.Dynamics.DelayEquilibriumStability.IsLocallyAsymptoticallyStable` on `ℝ × ℝ × ℝ`).

## Sources

- R. Qesmi and A. Hammoumi, "Lifting lockdown control measure assessment: from finite- to infinite-dimensional epidemic models for Covid-19", Infosys Science Foundation Series, Springer (2021), 159–190, doi:10.1007/978-981-16-2450-6_9 (arXiv:2012.05998, Section 1.7.2, "Bifurcations").
