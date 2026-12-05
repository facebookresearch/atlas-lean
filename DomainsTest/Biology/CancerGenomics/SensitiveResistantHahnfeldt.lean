/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SensitiveResistantHahnfeldt

/-!
# Tests for the sensitive–resistant Hahnfeldt model

Three parameter sets exercise the definitions and results:

* `p₀` (`λ₁ = λ₂ = τ₁ = τ₂ = μ = β₁ = β = 1`, `b = 11`, `d = 2`, `γ = 2`): at the doses
  `u = 0`, `v = 1` the steady state is `(4, 4, 8)`, with characteristic coefficients
  `a₂ = 14`, `a₁ = 88 / 3`, `a₀ = 32 / 3`; at `u = 3 / 2` the composition ratio drops to `1 / 2`.
* `p₂` (as `p₀` but `b = 5`, `d = 8`): a small steady tumour `(1 / 16, 1 / 16, 1 / 8)`.
* `p₃` (distinct rates `2, 3, 5, 7, 11, 13, 17, 19, 23, 29`): the field and the Jacobian at the
  state `(3, 5, 4)`, which tell apart every rate and every coordinate.
-/

open Real Set

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.SensitiveResistantHahnfeldt

open Domains.Biology.CancerGenomics.SensitiveResistantHahnfeldt

/-- Symmetric rates with steady state `(4, 4, 8)` at the doses `u = 0`, `v = 1`. -/
noncomputable def p₀ : Params where
  lam₁ := 1
  lam₂ := 1
  τ₁ := 1
  τ₂ := 1
  μ := 1
  b := 11
  d := 2
  β₁ := 1
  β := 1
  γ := 2
  lam₁_pos := one_pos
  lam₂_pos := one_pos
  τ₁_pos := one_pos
  τ₂_pos := one_pos
  b_pos := by norm_num
  d_pos := by norm_num
  μ_nonneg := zero_le_one
  β₁_nonneg := zero_le_one
  β_nonneg := zero_le_one
  γ_nonneg := by norm_num

/-- As `p₀` but with `b = 5` and `d = 8`: steady state `(1 / 16, 1 / 16, 1 / 8)` at `u = 0`,
`v = 1`. -/
noncomputable def p₂ : Params where
  lam₁ := 1
  lam₂ := 1
  τ₁ := 1
  τ₂ := 1
  μ := 1
  b := 5
  d := 8
  β₁ := 1
  β := 1
  γ := 2
  lam₁_pos := one_pos
  lam₂_pos := one_pos
  τ₁_pos := one_pos
  τ₂_pos := one_pos
  b_pos := by norm_num
  d_pos := by norm_num
  μ_nonneg := zero_le_one
  β₁_nonneg := zero_le_one
  β_nonneg := zero_le_one
  γ_nonneg := by norm_num

/-- Distinct rates `λ₁ = 2`, `λ₂ = 3`, `τ₁ = 5`, `τ₂ = 7`, `μ = 11`, `b = 13`, `d = 17`,
`β₁ = 19`, `β = 23`, `γ = 29`. -/
noncomputable def p₃ : Params where
  lam₁ := 2
  lam₂ := 3
  τ₁ := 5
  τ₂ := 7
  μ := 11
  b := 13
  d := 17
  β₁ := 19
  β := 23
  γ := 29
  lam₁_pos := by norm_num
  lam₂_pos := by norm_num
  τ₁_pos := by norm_num
  τ₂_pos := by norm_num
  b_pos := by norm_num
  d_pos := by norm_num
  μ_nonneg := by norm_num
  β₁_nonneg := by norm_num
  β_nonneg := by norm_num
  γ_nonneg := by norm_num

/-! ### Powers used below -/

theorem eight_rpow_two_thirds : (8 : ℝ) ^ ((2 : ℝ) / 3) = 4 := by
  rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
    show (3 : ℝ) * (2 / 3) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

theorem eight_rpow_neg_one_third : (8 : ℝ) ^ (-(1 : ℝ) / 3) = 1 / 2 := by
  rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
    show (3 : ℝ) * (-1 / 3) = -1 by norm_num, Real.rpow_neg_one]
  norm_num

theorem four_rpow_three_halves : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
    show (2 : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

theorem eighth_rpow_two_thirds : ((1 : ℝ) / 8) ^ ((2 : ℝ) / 3) = 1 / 4 := by
  rw [Real.div_rpow (by norm_num) (by norm_num), eight_rpow_two_thirds, Real.one_rpow]

theorem eighth_rpow_neg_one_third : ((1 : ℝ) / 8) ^ (-(1 : ℝ) / 3) = 2 := by
  rw [Real.div_rpow (by norm_num) (by norm_num), eight_rpow_neg_one_third, Real.one_rpow]
  norm_num

theorem quarter_rpow_three_halves : ((1 : ℝ) / 4) ^ ((3 : ℝ) / 2) = 1 / 8 := by
  rw [Real.div_rpow (by norm_num) (by norm_num), four_rpow_three_halves, Real.one_rpow]

/-! ### The steady-state quadratic -/

example : p₃.quadA = 10 := by norm_num [Params.quadA, p₃]

example (u : ℝ) : p₃.quadB u = 1 + 57 * u := by norm_num [Params.quadB, p₃]

example : p₃.quadC = -21 := by norm_num [Params.quadC, p₃]

example (u : ℝ) : p₃.disc u = (1 + 57 * u) ^ 2 + 840 := by
  norm_num [Params.disc, Params.quadA, Params.quadB, Params.quadC, p₃]

/-- `R = (√841 - 1) / 20 = 7 / 5` for `p₃` at `u = 0`. -/
theorem p₃_ratio_zero : p₃.ratio 0 = 7 / 5 := by
  have h : √(841 : ℝ) = 29 := by
    rw [show (841 : ℝ) = 29 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [Params.ratio, Params.disc, Params.quadA, Params.quadB, Params.quadC, p₃, h]

/-- Without chemotherapy, `α = (τ₁ R - τ₂) / λ₂ = 0`. -/
example : p₃.logRatio 0 = 0 := by
  rw [Params.logRatio, p₃_ratio_zero]
  norm_num [p₃]

theorem p₀_ratio_zero : p₀.ratio 0 = 1 := by
  have h : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [Params.ratio, Params.disc, Params.quadA, Params.quadB, Params.quadC, p₀, h]

/-- The dose `u = 3 / 2` lowers the ratio from `1` to `1 / 2`. -/
theorem p₀_ratio_three_halves : p₀.ratio (3 / 2) = 1 / 2 := by
  have h25 : √(25 : ℝ) = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [Params.ratio, Params.disc, Params.quadA, Params.quadB, Params.quadC, p₀, h25, h4]

theorem p₀_logRatio_zero : p₀.logRatio 0 = 0 := by
  rw [Params.logRatio, p₀_ratio_zero]
  norm_num [p₀]

/-- At `u = 3 / 2`, `α = -1 / 2 = -β₁ u R / (λ₁ R + λ₂)`. -/
example : p₀.logRatio (3 / 2) = -1 / 2 ∧
    -(p₀.β₁ * (3 / 2) * p₀.ratio (3 / 2)) / (p₀.lam₁ * p₀.ratio (3 / 2) + p₀.lam₂) = -1 / 2 := by
  rw [Params.logRatio, p₀_ratio_three_halves]
  norm_num [p₀]

/-- The ratio is antitone, and strictly drops here. -/
example : p₀.ratio (3 / 2) < p₀.ratio 0 ∧ p₀.ratio (3 / 2) ≤ p₀.ratio 0 := by
  refine ⟨?_, p₀.ratio_antitone (by norm_num)⟩
  rw [p₀_ratio_zero, p₀_ratio_three_halves]
  norm_num

/-! ### The field -/

/-- All three components at the state `(3, 5, 4)` for `p₃`. -/
example (u v : ℝ) : p₃.field u v ![3, 5, 4] =
    ![-6 * Real.log 2 + 20 - 57 * u, -15 * Real.log 2 - 20, -212 - 92 * u - 116 * v] := by
  have h8 : ((3 : ℝ) + 5) = 8 := by norm_num
  funext i
  fin_cases i <;> simp [Params.field, p₃, h8, eight_rpow_two_thirds] <;> ring_nf

/-- The state `(4, 4, 4)` is not a steady state of `p₀` at `u = 0`, `v = 1`. -/
example : p₀.field 0 1 ![4, 4, 4] ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  norm_num [Params.field, p₀] at h0

/-! ### The steady state of `p₀` -/

theorem p₀_margin : p₀.margin 0 1 = 8 := by
  rw [Params.margin, p₀_logRatio_zero]
  norm_num [p₀]

theorem p₀_capacity : p₀.capacity 0 1 = 8 := by
  rw [Params.capacity, p₀_margin, p₀_logRatio_zero, Real.exp_zero, mul_one,
    ← Real.div_rpow (by norm_num) (by norm_num [p₀])]
  norm_num [p₀, four_rpow_three_halves]

theorem p₀_steadyState : p₀.steadyState 0 1 = ![4, 4, 8] := by
  funext i
  fin_cases i <;>
    simp [Params.steadyState, p₀_capacity, p₀_logRatio_zero, p₀_ratio_zero] <;> norm_num

/-- `(4, 4, 8)` solves the steady-state equations, computed directly. -/
example : p₀.field 0 1 ![4, 4, 8] = 0 := by
  have h8 : ((4 : ℝ) + 4) = 8 := by norm_num
  funext i
  fin_cases i <;> norm_num [Params.field, p₀, h8, eight_rpow_two_thirds]

/-- The steady state exists, is unique and is `(4, 4, 8)`. -/
example : ∃! x : Fin 3 → ℝ, (∀ i, 0 < x i) ∧ p₀.field 0 1 x = 0 :=
  (p₀.existsUnique_steadyState_iff 0 1).2 (by rw [p₀_margin]; norm_num)

example {x : Fin 3 → ℝ} (hx : ∀ i, 0 < x i) (h : p₀.field 0 1 x = 0) : x = ![4, 4, 8] := by
  rw [← p₀_steadyState]
  exact ((p₀.field_eq_zero_iff hx).1 h).2

/-- At the anti-angiogenic dose `v = 5` the margin `b - μ - γ v` vanishes: no positive steady
state, and so no unique one. -/
example : p₀.margin 0 5 = 0 ∧ (∀ x : Fin 3 → ℝ, (∀ i, 0 < x i) → p₀.field 0 5 x ≠ 0) ∧
    ¬ ∃! x : Fin 3 → ℝ, (∀ i, 0 < x i) ∧ p₀.field 0 5 x = 0 := by
  have hm : p₀.margin 0 5 = 0 := by
    rw [Params.margin, p₀_logRatio_zero]
    norm_num [p₀]
  refine ⟨hm, fun x hx hf => ?_, fun h => ?_⟩
  · have := ((p₀.field_eq_zero_iff hx).1 hf).1
    linarith
  · have := (p₀.existsUnique_steadyState_iff 0 5).1 h
    linarith

/-- A larger dose `v = 6` makes the margin negative. -/
example : p₀.margin 0 6 < 0 := by
  rw [Params.margin, p₀_logRatio_zero]
  norm_num [p₀]

/-! ### Linearization -/

/-- The Jacobian of `p₃` at `(3, 5, 4)`, entry by entry; the third column is `λᵢ Nᵢ / K`. -/
example (u v : ℝ) : p₃.jacobian u v ![3, 5, 4] =
    !![-2 * Real.log 2 - 3 / 4 - 5 - 19 * u, -(3 / 4) + 7, 3 / 2;
      -(15 / 8) + 5, -3 * Real.log 2 - 15 / 8 - 7, 15 / 4;
      13 - 68 / 3, 13 - 68 / 3, -79 - 23 * u - 29 * v] := by
  have h8 : ((3 : ℝ) + 5) = 8 := by norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Params.jacobian, p₃, h8, eight_rpow_two_thirds, eight_rpow_neg_one_third] <;>
    ring_nf

theorem p₀_jacobian : p₀.jacobian 0 1 ![4, 4, 8] =
    !![-3 / 2, 1 / 2, 1 / 2; 1 / 2, -3 / 2, 1 / 2; 17 / 3, 17 / 3, -11] := by
  have h8 : ((4 : ℝ) + 4) = 8 := by norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Params.jacobian, p₀, h8, eight_rpow_two_thirds, eight_rpow_neg_one_third] <;>
    norm_num

/-- The characteristic coefficients at `(4, 4, 8)`: `a₂ = 14`, `a₁ = 88 / 3`, `a₀ = 32 / 3`,
and the formula `a₀ = 2 d K̄ ^ (2 / 3) e^{2α/3} (λ₁ τ₁ R² + λ₂ τ₂) / (3 R) = 32 / 3`. -/
example : ∃ a₂ a₁ a₀ : ℝ, (p₀.jacobian 0 1 (p₀.steadyState 0 1)).charpoly =
      Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X +
        Polynomial.C a₀ ∧ 0 < a₂ ∧ 0 < a₀ ∧ a₀ < a₂ * a₁ ∧ a₀ = 32 / 3 := by
  obtain ⟨a₂, a₁, a₀, hc, h₂, h₀, hlt, ha₀⟩ :=
    p₀.charpoly_jacobian_steadyState le_rfl zero_le_one (by rw [p₀_margin]; norm_num)
  refine ⟨a₂, a₁, a₀, hc, h₂, h₀, hlt, ?_⟩
  rw [ha₀, p₀_capacity, p₀_logRatio_zero, p₀_ratio_zero,
    show (8 : ℝ) ^ ((2 : ℝ) / 3) = 4 from eight_rpow_two_thirds]
  norm_num [p₀]

/-- The determinant at `(4, 4, 8)`, computed directly: `-det J = 32 / 3`. -/
example : -(p₀.jacobian 0 1 ![4, 4, 8]).det = 32 / 3 := by
  rw [p₀_jacobian, Matrix.det_fin_three]
  norm_num

/-- The Jacobian at the steady state of `p₀` is Hurwitz, and the state is locally exponentially
stable. -/
example : (p₀.jacobian 0 1 ![4, 4, 8]).IsHurwitz := by
  rw [← p₀_steadyState]
  exact (p₀.steadyState_of_d_lt_margin le_rfl zero_le_one
    (by rw [p₀_margin]; norm_num [p₀])).2.2

example : ∃ δ C r : ℝ, 0 < δ ∧ 0 < C ∧ 0 < r ∧ ∀ x₀ : Fin 3 → ℝ, ‖x₀ - ![4, 4, 8]‖ < δ →
    ∀ x : ℝ → Fin 3 → ℝ, x 0 = x₀ → (∀ t, 0 ≤ t → HasDerivAt x (p₀.field 0 1 (x t)) t) →
      ∀ t, 0 ≤ t → ‖x t - ![4, 4, 8]‖ ≤ C * Real.exp (-(r * t)) * ‖x₀ - ![4, 4, 8]‖ := by
  obtain ⟨δ, C, r, hδ, hC, hr, h⟩ :=
    p₀.steadyState_locallyExponentiallyStable le_rfl zero_le_one (by rw [p₀_margin]; norm_num)
  rw [p₀_steadyState] at h
  exact ⟨δ, C, r, hδ, hC, hr, fun x₀ hx₀ => (h x₀ hx₀).2⟩

/-! ### A small steady tumour (`p₂`) -/

theorem p₂_logRatio_zero : p₂.logRatio 0 = 0 := by
  have h : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hR : p₂.ratio 0 = 1 := by
    norm_num [Params.ratio, Params.disc, Params.quadA, Params.quadB, Params.quadC, p₂, h]
  rw [Params.logRatio, hR]
  norm_num [p₂]

theorem p₂_capacity : p₂.capacity 0 1 = 1 / 8 := by
  have hm : p₂.margin 0 1 = 2 := by
    rw [Params.margin, p₂_logRatio_zero]
    norm_num [p₂]
  rw [Params.capacity, hm, p₂_logRatio_zero, Real.exp_zero, mul_one,
    ← Real.div_rpow (by norm_num) (by norm_num [p₂])]
  norm_num [p₂, quarter_rpow_three_halves]

/-- The steady state `(1 / 16, 1 / 16, 1 / 8)` of `p₂` has `b (K̄ e^α - 1) + (2 / 3) d K̄ ^ (2 / 3)
e^{-α / 3} = -73 / 24 < 0`, yet its Jacobian is Hurwitz: existence alone gives stability. -/
example : p₂.b * (p₂.capacity 0 1 * Real.exp (p₂.logRatio 0) - 1) +
      2 / 3 * p₂.d * p₂.capacity 0 1 ^ ((2 : ℝ) / 3) * Real.exp (-(p₂.logRatio 0) / 3) < 0 ∧
    (p₂.jacobian 0 1 (p₂.steadyState 0 1)).IsHurwitz := by
  have hm : 0 < p₂.margin 0 1 := by
    rw [Params.margin, p₂_logRatio_zero]
    norm_num [p₂]
  refine ⟨?_, ?_⟩
  · rw [p₂_capacity, p₂_logRatio_zero, eighth_rpow_two_thirds]
    norm_num [p₂]
  · have hx := p₂.steadyState_pos hm
    exact p₂.isHurwitz_jacobian le_rfl zero_le_one hx ((p₂.field_eq_zero_iff hx).2 ⟨hm, rfl⟩)

/-! ### Doses with `α ≠ 0` -/

/-- `p₃` at the dose `u = 12 / 19`: `B = 37`, `Δ = 47²`, `R = 1 / 2` and `α = -3 / 2`. -/
theorem p₃_ratio : p₃.ratio (12 / 19) = 1 / 2 := by
  have h : √(2209 : ℝ) = 47 := by
    rw [show (2209 : ℝ) = 47 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [Params.ratio, Params.disc, Params.quadA, Params.quadB, Params.quadC, p₃, h]

example : p₃.logRatio (12 / 19) = -3 / 2 := by
  rw [Params.logRatio, p₃_ratio]
  norm_num [p₃]

theorem p₀_logRatio : p₀.logRatio (3 / 2) = -1 / 2 := by
  rw [Params.logRatio, p₀_ratio_three_halves]
  norm_num [p₀]

/-- The margin at `u = 3 / 2` carries the factor `e^α = e^{-1/2}`. -/
theorem p₀_margin_three_halves (v : ℝ) :
    p₀.margin (3 / 2) v = 11 * Real.exp (-1 / 2) - 1 - 3 / 2 - 2 * v := by
  rw [Params.margin, p₀_logRatio]
  norm_num [p₀]

/-- At `u = 3 / 2`, `v = 0`: `K̄ e^α = (m / d) ^ (3 / 2)` for the margin `m`, computed from the
definitions. -/
example : p₀.capacity (3 / 2) 0 * Real.exp (p₀.logRatio (3 / 2)) =
    (p₀.margin (3 / 2) 0 / p₀.d) ^ ((3 : ℝ) / 2) := by
  have hm : 0 ≤ p₀.margin (3 / 2) 0 := by
    rw [p₀_margin_three_halves]
    have := Real.add_one_le_exp (-1 / 2 : ℝ)
    linarith
  have hd : (0 : ℝ) ≤ p₀.d := by norm_num [p₀]
  rw [Params.capacity, Real.div_rpow hm hd]
  have he := (Real.exp_pos (p₀.logRatio (3 / 2))).ne'
  field_simp

/-- The third coordinate of the steady state is the capacity, also when `α ≠ 0`. -/
example : p₀.steadyState (3 / 2) 0 2 = p₀.capacity (3 / 2) 0 := rfl

/-- At `u = 3 / 2`, where `α = -1 / 2 ≠ 0`, the tumour coordinates of the steady state of `p₀`
satisfy `N̄₁ = N̄₂ / 2` and `N̄₁ + N̄₂ = K̄ e^{-1/2}`, computed from the definitions. -/
example (v : ℝ) : p₀.steadyState (3 / 2) v 0 = 1 / 2 * p₀.steadyState (3 / 2) v 1 ∧
    p₀.steadyState (3 / 2) v 0 + p₀.steadyState (3 / 2) v 1 =
      p₀.capacity (3 / 2) v * Real.exp (-1 / 2) := by
  simp only [Params.steadyState, Matrix.cons_val_zero, Matrix.cons_val_one, p₀_ratio_three_halves,
    p₀_logRatio]
  constructor <;> ring

/-- For `p₃` at `u = 0`, `R = 7 / 5 ≠ 1` separates the two tumour coordinates:
`N̄₁ = (7 / 5) N̄₂` and `N̄₁ + N̄₂ = K̄`. -/
example (v : ℝ) : p₃.steadyState 0 v 0 = 7 / 5 * p₃.steadyState 0 v 1 ∧
    p₃.steadyState 0 v 0 + p₃.steadyState 0 v 1 = p₃.capacity 0 v := by
  have hα : p₃.logRatio 0 = 0 := by
    rw [Params.logRatio, p₃_ratio_zero]
    norm_num [p₃]
  simp only [Params.steadyState, Matrix.cons_val_zero, Matrix.cons_val_one, p₃_ratio_zero, hα,
    Real.exp_zero, mul_one]
  constructor <;> ring

/-! ### Positive invariance and global existence -/

/-- Constant doses: solutions from positive states stay positive. -/
example {x : ℝ → Fin 3 → ℝ} {T : ℝ} (hx : ∀ t ∈ Ico 0 T, HasDerivAt x (p₃.field 1 1 (x t)) t)
    (h0 : ∀ i, 0 < x 0 i) : ∀ t ∈ Ico 0 T, ∀ i, 0 < x t i :=
  p₃.pos_of_hasDerivAt (u := fun _ => 1) (v := fun _ => 1) (U := 1) (V := 1)
    (fun _ _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ => ⟨zero_le_one, le_rfl⟩) hx h0

/-- A discontinuous bounded chemotherapy schedule (switched on at `t = 1`) is allowed for
invariance. -/
example {x : ℝ → Fin 3 → ℝ} {T : ℝ}
    (hx : ∀ t ∈ Ico 0 T, HasDerivAt x (p₃.field (if 1 < t then 1 else 0) 0 (x t)) t)
    (h0 : ∀ i, 0 < x 0 i) : ∀ t ∈ Ico 0 T, ∀ i, 0 < x t i := by
  refine p₃.pos_of_hasDerivAt (u := fun t => if 1 < t then 1 else 0) (U := 1) (V := 0)
    (fun t _ => ?_) (fun _ _ => ⟨le_rfl, le_rfl⟩) hx h0
  split_ifs <;> norm_num

/-- A periodic continuous schedule `u(t) = 1 + sin t`, `v = 0` has a global positive solution. -/
example : ∃ x : ℝ → Fin 3 → ℝ, x 0 = ![1, 2, 3] ∧
    ∀ t, 0 ≤ t → HasDerivAt x (p₃.field (1 + Real.sin t) 0 (x t)) t ∧ ∀ i, 0 < x t i := by
  refine p₃.exists_forall_hasDerivAt (u := fun t => 1 + Real.sin t) (v := fun _ => 0)
    (by fun_prop) continuous_const (fun t _ => ?_) (fun _ _ => le_rfl) ?_
  · linarith [Real.neg_one_le_sin t]
  · intro i
    fin_cases i <;> norm_num

end DomainsTest.Biology.CancerGenomics.SensitiveResistantHahnfeldt
