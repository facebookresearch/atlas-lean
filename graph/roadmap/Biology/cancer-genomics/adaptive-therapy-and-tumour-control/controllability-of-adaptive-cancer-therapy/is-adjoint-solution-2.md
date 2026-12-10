# Adjoint system, weak solution

Around `(φ̄, μ̄, σ̄)` with control `ū` (the system for
`χ = 0`, as in Section 5), the adjoint fields `p, r` with gradient fields `Dp, Dr` lie in the
weak class, and, with `q` eliminated through (5.24) and (5.29),
`⟨q, z⟩ = ⟪∇p, ∇z⟫ + (P(φ̄)(p - r), z)`:

* for every test function `w`, the adjoint weight `z_w = adjointWeight φ̄(t) w` has a weak
  gradient `Z t` on `Ω` for a.e. `t`, and for every time test function `θ` the integrand
  `p w θ' + (⟪∇p, Z⟫ + P(φ̄)(p - r) z_w - P'(φ̄)(σ̄ - μ̄)(p - r) w +`
  `p h'(φ̄) ū w - α_Q(φ̄ - φ_Q) w) θ` is integrable on `Q_T` with integral `0` (equations
  (5.23) and (5.28));
* for all `θ, w`, `r w θ' + (⟪∇r, ∇w⟫ - P(φ̄)(p - r) w - β_Q(σ̄ - σ_Q) w) θ` is integrable on `Q_T`
  with integral `0` (equations (5.25) and (5.30));
* `p(T) = α_Ω(φ̄(T) - φ_Ω)` and `r(T) = β_Ω(σ̄(T) - σ_Ω)` a.e. on `Ω`.

## Sources

- M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, system (5.23)–(5.27), formulation (5.28)–(5.30) and Theorem 5.7.
