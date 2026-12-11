# Exponential convergence near a linearly stable equilibrium

Let `x` be an equilibrium of
the incidence-driven vaccination game at which `IsLinearlyStable P x` holds. Then there are
`δ, C, a > 0` such that every solution `c` of `c' = vectorField P c` on `[0, ∞)` with
`‖c 0 - x‖ < δ` satisfies `‖c t - x‖ ≤ C e^{-a t} ‖c 0 - x‖` for all `t ≥ 0`.

## Sources

- Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3, proof of Theorem 2 (local asymptotic stability from the linearization); A. M. Lyapunov (1892), Lyapunov's indirect method (`MathlibExt.Analysis.ODE.LinearizedStability`).
