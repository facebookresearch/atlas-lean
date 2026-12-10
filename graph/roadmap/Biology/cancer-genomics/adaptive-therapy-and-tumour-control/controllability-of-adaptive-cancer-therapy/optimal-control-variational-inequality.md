# First-order necessary optimality condition

**First-order necessary optimality condition** (Fornoni, Theorem 5.9). Assume `N ∈ {2, 3}`,
`Ω = {ρΩ < 0}` is a bounded connected `C²` domain, `T > 0`, hypotheses A1–A7, B1, B2, no
chemotaxis (`χ = 0`), C1–C4, C5 (compatible `H²` initial data with fields), let `(ū, v̄)` be an
optimal control of (CP) with optimal state `(φ̄, μ̄, σ̄)` (`ControlProblem.IsOptimalControl`), and
let `(p, r)` be a weak solution of the adjoint system around it. Then for every
`(u, v) ∈ 𝒰_ad × 𝒱_ad`,
`∫_{Q_T} (-h(φ̄) p + α_u ū)(u - ū) + ∫_{Q_T} (r + β_v v̄)(v - v̄) ≥ 0`
(`ControlProblem.OptimalityVI`).

## Sources

- M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, Theorem 5.9.
