# Boundedness and Hölder continuity of weak solutions

**Boundedness and Hölder continuity of weak solutions** (Fornoni, Propositions 4.1, 4.4 and
4.5). Assume `N ∈ {2, 3}`, `Ω = {ρΩ < 0}` is a bounded connected `C²` domain, `T > 0`,
hypotheses A1–A7, B7 (`P` bounded), no chemotaxis (`χ = 0`), controls `u, v ∈ L^∞(Q_T)` and
initial data `φ₀, σ₀ ∈ L^∞(Ω)` (so A8 and A9 hold). Then there is `C₀` with `|φ| ≤ C₀` and
`|σ| ≤ C₀` a.e. on `Q_T` for every weak solution `(φ, μ, σ)` on `(0, T)`
(`Model.IsWeakSolution`); and for every `δ ∈ (0, T)` there are `C` and `β ∈ (0, 1)` such that
every weak solution agrees a.e. on `Q_T` with functions `φ', σ'` satisfying
`|φ'(t, x) - φ'(s, y)| + |σ'(t, x) - σ'(s, y)| ≤ C (‖x - y‖^β + |t - s|^{β/2})` for all
`t, s ∈ [δ, T]` and `x, y ∈ Ω̄`. The Hölder estimate is stated away from `t = 0`, since
`L^∞` initial data need not be continuous.

## Sources

- M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, Propositions 4.1, 4.4 and 4.5.
