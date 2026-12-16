# Backward and forward bifurcation from waning immunity

**Backward and forward bifurcation from waning immunity** (Jing, Xue and Yang 2024,
Theorem 1.1). Assume the source's standing hypotheses (`Params.Admissible`: positive rates,
`0 < ρ ≤ 1`, `θ, ε ∈ (0, 1]`, and a reinfection profile `β_{r0}` increasing on `[0, ∞)` with
values in `(0, 1]`) and a positive critical reinfection scale `β̄*` (`Params.criticalBeta`, at
which `R₀ = 1` by `Params.reproductionNumber_criticalBeta`). If the coefficient `a` of eq. (3),
with its misprint corrected (`Params.bifurcationCoefficient`), is positive, the disease-free
equilibrium undergoes at `β̄ = β̄*` a transcritical bifurcation
(`Params.HasTranscriticalBifurcation`) along a branch of negative slope: it is backward, so that
the endemic equilibria near the disease-free equilibrium have `R₀ < 1`
(`Params.HasTranscriticalBifurcation.backward`). If `a < 0`, it undergoes one along a branch of
positive slope: it is forward, so that those equilibria have `R₀ > 1`
(`Params.HasTranscriticalBifurcation.forward`).

## Sources

- S. Jing, L. Xue and J. Yang, *Backward bifurcation arising from decline of immunity against emerging infectious diseases*, Applied Mathematics Letters 158 (2024), 109241 (preprint arXiv:2406.01957), Theorem 1.1, eq. (3) and §2.
