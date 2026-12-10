# Threshold-delay COVID-19 model: Lyapunov stability

The equilibrium `(S, A, I)` is
Lyapunov stable for the threshold-delay model: for every `ε > 0` there is `δ > 0` such that every
solution (`IsSolution`) whose history on `(-∞, 0]` stays within `δ` of `(S, A, I)` in each
component stays within `ε` of it in each component for all `t ≥ 0`
(`MathlibExt.Dynamics.DelayEquilibriumStability.IsLyapunovStable` on `ℝ × ℝ × ℝ`). An
equilibrium that is not stable is unstable.

## Sources

- R. Qesmi and A. Hammoumi, "Lifting lockdown control measure assessment: from finite- to infinite-dimensional epidemic models for Covid-19", Infosys Science Foundation Series, Springer (2021), 159–190, doi:10.1007/978-981-16-2450-6_9 (arXiv:2012.05998, Section 1.7.2, "Bifurcations").
