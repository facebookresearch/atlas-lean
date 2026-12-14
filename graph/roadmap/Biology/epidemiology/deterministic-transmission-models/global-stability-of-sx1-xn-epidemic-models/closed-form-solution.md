# Closed-form solution of the non-population-conserving SIR model

Let `γ > 0`,
`S₀ > 0`, `I₀ > 0` and `C = S₀ / I₀`. For the SIR-NC model (`IsSolution`) with constant
infection rate `λ` (written `lam`) and removal rate `γ`, some solution has `S(0) = S₀` and
`I(0) = I₀`, and every such solution satisfies:

* `S(t) > 0` and `I(t) > 0` for all `t ≥ 0`;
* for every real `β`, the removed sub-compartment `R' = β I` with `R(0) = 0` (derivatives at
  every `t ≥ 0`) has a solution, and every solution is the quadrature `R(t) = β ∫₀ᵗ I(s) ds`
  for all `t ≥ 0`;
* an outbreak occurs, `I'(0) > 0`, iff `λ / γ > 1 + I₀ / S₀`;
* if `λ ≠ γ`, then for all `t ≥ 0`
  `I(t) = I₀ ((1 + C e^{-(λ - γ) t}) / (1 + C))^{-λ / (λ - γ)} e^{-γ t}` and
  `S(t) = S₀ ((e^{(λ - γ) t} + C) / (1 + C))^{-λ / (λ - γ)}`;
* if `λ > γ`, the infectives peak at `T_max = (log (C (λ - γ) / γ))⁺ / (λ - γ)`: they increase
  strictly for `0 ≤ t ≤ T_max` and decrease strictly for `t ≥ T_max`, so `I(t) < I(T_max)` for
  every `t ≥ 0` other than `T_max`; moreover `I'(T_max) = 0` when `C (λ - γ) / γ ≥ 1`, and
  `T_max > 0` iff `I'(0) > 0`;
* if `λ < γ`, then `I'(t) < 0` for all `t ≥ 0`: the infectives decrease strictly from the start,
  so they peak at `T_max = 0`.

For continuous time-dependent rates `λ(t)` and `γ(t)` (written `lamt` and `γt`), some solution
has these initial values, and every such solution satisfies, for all `t ≥ 0`,
`I(t) = I₀ exp (∫₀ᵗ (λ(s) C e^{-∫₀ˢ (λ - γ)} / (1 + C e^{-∫₀ˢ (λ - γ)}) - γ(s)) ds)`. If moreover
`λ(t) ≥ 0` and `γ(t) > 0` for all `t ≥ 0`, every time `T_max ≥ 0` at which `I` attains its
maximum over `t ≥ 0` solves `∫₀^{T_max} (λ - γ) dt = (log z)⁺` with
`z = C (λ(T_max) - γ(T_max)) / γ(T_max)`, where `(log z)⁺` is read as `0` for `z ≤ 1`, a
nonpositive `z` included.

With imported infections (`IsImportSolution`) at a constant rate `ν ≥ 0`, if `λ ≠ γ`,
`λ - γ + ν ≠ 0` and `I₀ (λ - γ + ν) + S₀ ν ≠ 0`, let `C₁ = S₀ (λ - γ) / (I₀ (λ - γ + ν) + S₀ ν)`.
Some solution has these initial values, and every such solution satisfies, for all `t ≥ 0`,
`S(t) = S₀ ((1 + C₁ e^{-(λ - γ + ν) t}) / (1 + C₁))^{-λ / (λ - γ)} e^{-(λ + ν) t}` and
`I(t) = I₀ ((1 + C₁ e^{-(λ - γ + ν) t}) / (1 + C₁))^{-λ / (λ - γ)} e^{-γ t} +
ν ∫₀ᵗ ((1 + C₁ e^{-(λ - γ + ν) t}) / (1 + C₁ e^{-(λ - γ + ν) s}))^{-λ / (λ - γ)} e^{-γ (t - s)}
S(s) ds`.

All solutions here have two-sided derivatives at every `t ≥ 0`. Source: V. S. Borkar and
D. Manjunath, *Revisiting SIR in the age of COVID-19: explicit solutions and control problems*,
SIAM J. Control Optim. 60 (2022) S370–S395; arXiv:2010.06445, §2 (the model, the outbreak
condition and Theorem 1) and §3.1 (Theorem 2).
