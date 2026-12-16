/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SensitiveResistantHahnfeldt

/-!
# The sensitive–resistant Hahnfeldt model under combined therapy

One statement of what `Domains.Biology.CancerGenomics.SensitiveResistantHahnfeldt` proves about
the model of Bodzioch, Bajger and Foryś: positive invariance of the open orthant for bounded
nonnegative doses, global existence for continuous nonnegative doses, and, for constant doses
`u, v ≥ 0`, the unique positive steady state with its existence condition, the Routh–Hurwitz
coefficients of its Jacobian and its local exponential stability.

## Main results

* `Params.wellPosed_and_steadyState_stable`: the statement.

## References

* M. Bodzioch, P. Bajger, U. Foryś, "Angiogenesis and chemotherapy resistance: optimizing
  chemotherapy scheduling using mathematical modeling", J. Cancer Res. Clin. Oncol. 147 (2021)
  2281–2299, System (1) and Appendix (Propositions 1–4),
  <https://doi.org/10.1007/s00432-021-03657-9>.
-/

open Real Set

@[expose] public section

namespace Domains.Biology.CancerGenomics.SensitiveResistantHahnfeldt

namespace Params

variable (p : Params)

/-- **The sensitive–resistant Hahnfeldt model under chemotherapy and anti-angiogenic therapy.**
For the parameters `p` (with `λ₁, λ₂, τ₁, τ₂, b, d > 0` and `μ, β₁, β, γ ≥ 0`), the
right-hand side `f = Params.field`, and `A, B, C, Δ, R, α, K̄, (N̄₁, N̄₂, K̄)` of
`Params.quadA`, `Params.quadB`, `Params.quadC`, `Params.disc`, `Params.ratio`,
`Params.logRatio`, `Params.capacity` and `Params.steadyState`:

1. *Positive invariance.* For every time `T`, bounds `U, V`, doses `u, v` with `0 ≤ u(t) ≤ U` and
   `0 ≤ v(t) ≤ V` for `0 ≤ t < T`, and solution `x` of `x'(t) = f(u(t), v(t), x(t))` at every
   `0 ≤ t < T` with `N₁(0), N₂(0), K(0) > 0`, the coordinates of `x(t)` are positive for
   `0 ≤ t < T`.
2. *Global existence.* For doses `u, v` continuous on `ℝ` and nonnegative on `[0, ∞)` and every
   initial state with `N₁(0), N₂(0), K(0) > 0`, there is a solution, differentiable at every
   `t ≥ 0`, with positive coordinates for all `t ≥ 0`.
3. *Steady state.* For constant doses `u, v ≥ 0`: `Δ = B² - 4 A C > 0` and `R > 0`; there is
   exactly one steady state with `N₁, N₂, K > 0` if and only if `b e^α - μ - β u - γ v > 0`;
   every steady state with `N₁, N₂, K > 0` has `b e^α - μ - β u - γ v > 0` and equals
   `(N̄₁, N̄₂, K̄)`, so there is none when `b e^α - μ - β u - γ v ≤ 0`; and when
   `b e^α - μ - β u - γ v > 0`, `(N̄₁, N̄₂, K̄)` is that steady state, with positive coordinates
   and `f(u, v, (N̄₁, N̄₂, K̄)) = 0`, and it has `N̄₁ = R N̄₂`, `N̄₁ + N̄₂ = K̄ e^α` and
   `K̄ = (b e^α - μ - β u - γ v) ^ (3 / 2) / (d ^ (3 / 2) e^α)`; the characteristic polynomial of
   the Jacobian there is `X³ + a₂ X² + a₁ X + a₀` with `a₂ > 0`, `a₀ > 0`, `a₀ < a₂ a₁` and
   `a₀ = 2 d K̄ ^ (2 / 3) e^{2α/3} (λ₁ τ₁ R² + λ₂ τ₂) / (3 R)`; and it is locally exponentially
   stable: there are `δ, C, r > 0` such that every initial state within sup-distance `δ` of it
   starts a solution defined for all `t ≥ 0`, and every such solution `x` satisfies
   `‖x(t) - (N̄₁, N̄₂, K̄)‖ ≤ C e^{-r t} ‖x(0) - (N̄₁, N̄₂, K̄)‖` for `t ≥ 0`.

Source: M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), System (1)
and Appendix, Propositions 1–4; the stability of every existing steady state and the stated
`a₀` are derived with the corrected Jacobian entries of `Params.jacobian`. -/
theorem wellPosed_and_steadyState_stable :
    (∀ (u v : ℝ → ℝ) (x : ℝ → Fin 3 → ℝ) (T U V : ℝ),
        (∀ t ∈ Ico 0 T, 0 ≤ u t ∧ u t ≤ U) → (∀ t ∈ Ico 0 T, 0 ≤ v t ∧ v t ≤ V) →
        (∀ t ∈ Ico 0 T, HasDerivAt x (p.field (u t) (v t) (x t)) t) → (∀ i, 0 < x 0 i) →
        ∀ t ∈ Ico 0 T, ∀ i, 0 < x t i) ∧
      (∀ u v : ℝ → ℝ, Continuous u → Continuous v → (∀ t, 0 ≤ t → 0 ≤ u t) →
        (∀ t, 0 ≤ t → 0 ≤ v t) → ∀ x₀ : Fin 3 → ℝ, (∀ i, 0 < x₀ i) →
        ∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧
          ∀ t, 0 ≤ t → HasDerivAt x (p.field (u t) (v t) (x t)) t ∧ ∀ i, 0 < x t i) ∧
      ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
        0 < p.disc u ∧ 0 < p.ratio u ∧
        ((∃! x : Fin 3 → ℝ, (∀ i, 0 < x i) ∧ p.field u v x = 0) ↔ 0 < p.margin u v) ∧
        (∀ x : Fin 3 → ℝ, (∀ i, 0 < x i) → p.field u v x = 0 →
          0 < p.margin u v ∧ x = p.steadyState u v) ∧
        (0 < p.margin u v →
          (∀ i, 0 < p.steadyState u v i) ∧ p.field u v (p.steadyState u v) = 0 ∧
          p.steadyState u v 0 = p.ratio u * p.steadyState u v 1 ∧
          p.steadyState u v 0 + p.steadyState u v 1 =
            p.capacity u v * Real.exp (p.logRatio u) ∧
          p.steadyState u v 2 = p.margin u v ^ ((3 : ℝ) / 2) /
            (p.d ^ ((3 : ℝ) / 2) * Real.exp (p.logRatio u)) ∧
          (∃ a₂ a₁ a₀ : ℝ, (p.jacobian u v (p.steadyState u v)).charpoly =
              Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 +
                Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀ ∧
            0 < a₂ ∧ 0 < a₀ ∧ a₀ < a₂ * a₁ ∧
            a₀ = 2 * p.d * p.capacity u v ^ ((2 : ℝ) / 3) * Real.exp (2 * p.logRatio u / 3) *
              (p.lam₁ * p.τ₁ * p.ratio u ^ 2 + p.lam₂ * p.τ₂) / (3 * p.ratio u)) ∧
          ∃ δ C r : ℝ, 0 < δ ∧ 0 < C ∧ 0 < r ∧ ∀ x₀ : Fin 3 → ℝ,
            ‖x₀ - p.steadyState u v‖ < δ →
            (∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivAt x (p.field u v (x t)) t) ∧
            ∀ x : ℝ → Fin 3 → ℝ, x 0 = x₀ → (∀ t, 0 ≤ t → HasDerivAt x (p.field u v (x t)) t) →
              ∀ t, 0 ≤ t → ‖x t - p.steadyState u v‖ ≤
                C * Real.exp (-(r * t)) * ‖x₀ - p.steadyState u v‖) := by
  refine ⟨fun u v x T U V hu hv hx h0 => p.pos_of_hasDerivAt hu hv hx h0,
    fun u v hu hv hu₀ hv₀ x₀ hx₀ => p.exists_forall_hasDerivAt hu hv hu₀ hv₀ hx₀,
    fun u v hu hv => ⟨p.disc_pos u, p.ratio_pos u, p.existsUnique_steadyState_iff u v,
      fun x hx hf => (p.field_eq_zero_iff hx).1 hf,
      fun hm => ⟨p.steadyState_pos hm, (p.field_eq_zero_iff (p.steadyState_pos hm)).2 ⟨hm, rfl⟩,
        p.steadyState_zero_eq u v, p.steadyState_add u v, rfl,
        p.charpoly_jacobian_steadyState hu hv hm,
        p.steadyState_locallyExponentiallyStable hu hv hm⟩⟩⟩

end Params

end Domains.Biology.CancerGenomics.SensitiveResistantHahnfeldt
