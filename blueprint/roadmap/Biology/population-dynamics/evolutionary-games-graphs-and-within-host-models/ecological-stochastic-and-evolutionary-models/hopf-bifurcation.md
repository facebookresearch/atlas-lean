# Hopf bifurcation driven by fear

In the dual-fear SIP model, vary one fear level, `k₁`
(`κ k = (k, k₂)`) or `k₂` (`κ k = (k₁, k)`), the other parameters being fixed, and let `e(k)` be a
branch of equilibria for fear levels near a critical value `kᴴ > 0`, continuous at `kᴴ`, with
`e(kᴴ)` of positive densities. Write the characteristic polynomial of the Jacobian matrix
`J(e(k))` at fear level `k` as `λ³ + Ψ₁(k) λ² + Ψ₂(k) λ + Ψ₃(k)`. If `Ψ₁(kᴴ) > 0`, `Ψ₃(kᴴ) > 0`,
`Ψ₁(kᴴ) Ψ₂(kᴴ) = Ψ₃(kᴴ)`, and `Ψ₁ Ψ₂ - Ψ₃` has a nonzero derivative at `kᴴ`, then for every
`ε > 0` there are a fear level `k` with `|k - kᴴ| < ε` and a nonconstant periodic solution of the
model at fear level `k`, defined for all times, that stays within `ε` of `e(kᴴ)`.

The source's version: a Hopf bifurcation occurs near the coexistence equilibrium `E₄` as `k₂`
(Theorem 5.3) or `k₁` (Theorem 5.4) crosses a critical value `kᴴ` with `Ψ₁(kᴴ) > 0`,
`Ψ₃(kᴴ) > 0`, `Ψ₁(kᴴ) Ψ₂(kᴴ) = Ψ₃(kᴴ)` and `(Ψ₁ Ψ₂)'(kᴴ) ≠ Ψ₃'(kᴴ)`.

## Sources

- K. Antwi-Fordjour, S. P. Westmoreland and K. H. Bearden, "Dual fear phenomenon in an eco-epidemiological model with prey aggregation", Eur. Phys. J. Plus 139 (2024) 518, arXiv:2308.06772, Theorems 5.3 and 5.4; the periodic solutions are those of the Hopf bifurcation theorem (L. Perko, *Differential Equations and Dynamical Systems*, 3rd ed., Springer (2001), §4.4).
