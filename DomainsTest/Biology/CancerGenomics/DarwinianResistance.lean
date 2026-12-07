/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.DarwinianResistance
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the interior equilibrium of sensitive–resistant Darwinian dynamics
-/

open Real Domains.Biology.CancerGenomics.DarwinianResistance

namespace DomainsTest.Biology.CancerGenomics.DarwinianResistance

/-- `∂_v G`, for the computations of `field` below. -/
private theorem hasDerivAt_fitness (M : Model) (xS xR : ℝ) {v : ℝ} (hv : M.k + M.b * v ≠ 0) :
    HasDerivAt (fun w ↦ M.fitness w xS xR)
      (-(M.g * (M.rmax * exp (-(M.g * v)) * (1 - (M.αRS * xS + M.αRR * xR) / M.K))) +
        M.b * M.m / (M.k + M.b * v) ^ 2) v := by
  have h₁ := ((((hasDerivAt_id v).const_mul M.g).neg).exp.const_mul M.rmax).mul_const
    (1 - (M.αRS * xS + M.αRR * xR) / M.K)
  have h₂ := (hasDerivAt_const v M.m).div (((hasDerivAt_id v).const_mul M.b).const_add M.k) hv
  convert (h₁.sub_const M.d).sub h₂ using 1
  · funext w
    simp [Model.fitness]
  · simp only [id, Pi.neg_apply]
    field_simp
    ring

/-- Parameters with `u_R* = 0`: `g = d = k = m = σ = 1`, `b = 2`, `r_max = 4`, `K = 3`, and
competition coefficients `α_SS = α_RR = 1` and `α_SR = α_RS = a`. -/
private noncomputable def M (a : ℝ) : Model :=
  ⟨4, 3, 1, 1, 2, 1, 1, 1, 1, a, a, 1⟩

/-- For these parameters, `√(m² g² + 4 m g d b) = 3` and `u_R* = 0`. -/
private theorem singularLevel_M (a : ℝ) : (M a).singularLevel = 0 := by
  have : √((1 : ℝ) ^ 2 * 1 ^ 2 + 4 * 1 * 1 * 1 * 2) = 3 := by
    rw [show (1 : ℝ) ^ 2 * 1 ^ 2 + 4 * 1 * 1 * 1 * 2 = 3 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  simp only [Model.singularLevel, M, this]
  norm_num

/-- A state `(x_S, x_R, 0)` with `x_S + a x_R = 3 / 2` and `a x_S + x_R = 3 / 2` is an
equilibrium of `field` for the parameters `M a`. -/
private theorem field_M_eq_zero {a xS xR : ℝ} (h₁ : xS + a * xR = 3 / 2)
    (h₂ : a * xS + xR = 3 / 2) : (M a).field ![xS, xR, 0] = 0 := by
  have hd : deriv (fun v ↦ (M a).fitness v xS xR) 0 = 0 := by
    rw [(hasDerivAt_fitness (M a) xS xR (v := 0) (by simp [M])).deriv]
    simp only [M, mul_zero, neg_zero, exp_zero, add_zero]
    linear_combination (4 / 3 : ℝ) * h₂
  ext i
  fin_cases i
  · simp only [Model.field, M]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply]
    linear_combination (-(4 / 3) * xS : ℝ) * h₁
  · simp only [Model.field, Model.fitness, M]
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply, mul_zero, neg_zero,
      exp_zero, mul_one, add_zero, div_one]
    linear_combination (-(4 / 3) * xR : ℝ) * h₂
  · simp [Model.field, hd]

/-- Non-vacuity: with `a = 1 / 2`, the state `(1, 1, 0)`, with `x_S, x_R > 0` and `u_R ≥ 0`, is
an equilibrium of `field`, and it lies at the singular resistance level `u_R* = 0`. -/
example : (M (1 / 2)).field ![1, 1, 0] = 0 ∧ (M (1 / 2)).singularLevel = 0 :=
  ⟨field_M_eq_zero (by norm_num) (by norm_num), singularLevel_M _⟩

/-- Theorem 1 for `D = 3 / 4 > 0`: with `a = 1 / 2`, the Jacobian at the interior equilibrium
`(1, 1, 0)` has the eigenvalues `-2 / 3`, `-2` and `-6` (here `T = 8 / 3`, `P = 4 / 3` and
`s = 4 / 3`), and it is Hurwitz. -/
example : ∃ J : Matrix (Fin 3) (Fin 3) ℝ,
    HasFDerivAt (M (1 / 2)).field (Matrix.toLin' J).toContinuousLinearMap ![1, 1, 0] ∧
    (∀ z : ℂ, z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ↔
      z = -2 / 3 ∨ z = -2 ∨ z = -6) ∧ J.IsHurwitz := by
  have hx := field_M_eq_zero (a := 1 / 2) (xS := 1) (xR := 1) (by norm_num) (by norm_num)
  have h := (M (1 / 2)).interior_equilibrium_spec (by norm_num [M]) (by norm_num [M])
    (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) (by norm_num [M])
    (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) (by norm_num [M])
  obtain ⟨-, -, -, -, hint⟩ := h
  obtain ⟨-, -, -, J, hJ, hspec, -, hstab, -⟩ := hint ![1, 1, 0] hx (by simp) (by simp) (by simp)
  simp only [singularLevel_M] at hspec hstab
  simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, neg_zero, exp_zero, mul_one,
    add_zero] at hspec hstab
  refine ⟨J, hJ, fun z ↦ ?_, hstab (by norm_num)⟩
  have := hspec (4 / 3) (by push_cast; norm_num) z
  rw [← Complex.coe_algebraMap] at this
  refine this.trans ?_
  norm_num

/-- Local exponential stability for `D = 3 / 4 > 0`: with `a = 1 / 2`, solutions from the states
near the interior equilibrium `(1, 1, 0)` exist for all `t ≥ 0` and approach it exponentially
fast. -/
example : ∃ δ C α : ℝ, 0 < δ ∧ 0 < C ∧ 0 < α ∧ ∀ y₀ : Fin 3 → ℝ, ‖y₀ - ![1, 1, 0]‖ < δ →
    (∃ y : ℝ → Fin 3 → ℝ, y 0 = y₀ ∧ ∀ t, 0 ≤ t → HasDerivAt y ((M (1 / 2)).field (y t)) t) ∧
    ∀ y : ℝ → Fin 3 → ℝ, y 0 = y₀ → (∀ t, 0 ≤ t → HasDerivAt y ((M (1 / 2)).field (y t)) t) →
      ∀ t, 0 ≤ t → ‖y t - ![1, 1, 0]‖ ≤ C * exp (-(α * t)) * ‖y₀ - ![1, 1, 0]‖ :=
  (M (1 / 2)).interior_equilibrium_exponentially_stable (by norm_num [M]) (by norm_num [M])
    (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) (by norm_num [M])
    (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) (by norm_num [M])
    (by norm_num [M]) ![1, 1, 0] (field_M_eq_zero (by norm_num) (by norm_num)) (by simp)
    (by simp) (by simp)

/-- `D = -3 < 0`: with `a = 2`, the state `(1 / 2, 1 / 2, 0)` is an interior equilibrium and a
saddle: the Jacobian has the real eigenvalues `2 / 3 > 0`, `-2` and `-6` (here `T = 4 / 3`,
`P = -4 / 3` and `√(T² - 4 P) = 8 / 3`). -/
example : (M 2).field ![1 / 2, 1 / 2, 0] = 0 ∧ ∃ J : Matrix (Fin 3) (Fin 3) ℝ,
    HasFDerivAt (M 2).field (Matrix.toLin' J).toContinuousLinearMap ![1 / 2, 1 / 2, 0] ∧
    ∀ z : ℂ, z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ↔ z = 2 / 3 ∨ z = -2 ∨ z = -6 := by
  have hx := field_M_eq_zero (a := 2) (xS := 1 / 2) (xR := 1 / 2) (by norm_num) (by norm_num)
  have h := (M 2).interior_equilibrium_spec (by norm_num [M]) (by norm_num [M])
    (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) (by norm_num [M])
    (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) (by norm_num [M])
  obtain ⟨-, -, -, -, hint⟩ := h
  obtain ⟨-, -, -, J, hJ, hspec, -, -, -⟩ :=
    hint ![1 / 2, 1 / 2, 0] hx (by simp) (by simp) (by simp)
  simp only [singularLevel_M] at hspec
  simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, neg_zero, exp_zero, mul_one,
    add_zero] at hspec
  refine ⟨hx, J, hJ, fun z ↦ ?_⟩
  have := hspec (8 / 3) (by push_cast; norm_num) z
  rw [← Complex.coe_algebraMap] at this
  refine this.trans ?_
  norm_num

/-- Item 8 for `D = -3 < 0`: with `a = 2`, the Jacobian at the interior equilibrium
`(1 / 2, 1 / 2, 0)` has a positive eigenvalue. -/
example : ∃ J : Matrix (Fin 3) (Fin 3) ℝ,
    HasFDerivAt (M 2).field (Matrix.toLin' J).toContinuousLinearMap ![1 / 2, 1 / 2, 0] ∧
    ∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) := by
  have hx := field_M_eq_zero (a := 2) (xS := 1 / 2) (xR := 1 / 2) (by norm_num) (by norm_num)
  have h := (M 2).interior_equilibrium_spec (by norm_num [M]) (by norm_num [M])
    (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) (by norm_num [M])
    (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) (by norm_num [M])
  obtain ⟨-, -, -, -, hint⟩ := h
  obtain ⟨-, -, -, J, hJ, -, -, -, h8⟩ :=
    hint ![1 / 2, 1 / 2, 0] hx (by simp) (by simp) (by simp)
  exact ⟨J, hJ, h8 (by norm_num [M])⟩

/-- `interior_equilibrium_saddle` for `D = -3 < 0`: with `a = 2`, the Jacobian at the interior
equilibrium `(1 / 2, 1 / 2, 0)` has a negative and a positive real eigenvalue. -/
example : ∃ J : Matrix (Fin 3) (Fin 3) ℝ,
    HasFDerivAt (M 2).field (Matrix.toLin' J).toContinuousLinearMap ![1 / 2, 1 / 2, 0] ∧
    ∃ r s : ℝ, r < 0 ∧ 0 < s ∧ (r : ℂ) ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ∧
      (s : ℂ) ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) := by
  obtain ⟨J, hJ, -, hsp, hneg, hpos, -⟩ := (M 2).interior_equilibrium_saddle (by norm_num [M])
    (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) (by norm_num [M])
    (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) (by norm_num [M])
    (by norm_num [M]) (by norm_num [M]) ![1 / 2, 1 / 2, 0]
    (field_M_eq_zero (by norm_num) (by norm_num)) (by simp) (by simp) (by simp)
  exact ⟨J, hJ, _, _, hneg, hpos, (hsp _).2 (Or.inr (Or.inl rfl)), (hsp _).2 (Or.inl rfl)⟩

/-- `D ≠ 0` is needed for the formulas: with `a = 1`, `D = 0`, and every state `(x_S, x_R, 0)`
with `x_S, x_R > 0` and `x_S + x_R = 3 / 2` is an interior equilibrium. -/
example : (M 1).αSS * (M 1).αRR - (M 1).αSR * (M 1).αRS = 0 ∧
    ∀ xS : ℝ, 0 < xS → xS < 3 / 2 → (M 1).field ![xS, 3 / 2 - xS, 0] = 0 :=
  ⟨by norm_num [M], fun _ _ _ ↦ field_M_eq_zero (by ring) (by ring)⟩

/-- The competition coefficient `α = (1 - e^{1/4} / 5) / 0.7 = (10 / 7) (1 - e^{1/4} / 5)` of the
next example is positive. -/
private theorem alpha_pos : 0 < 10 / 7 * (1 - exp (1 / 4) / 5) := by
  have : exp (1 / 4) < 5 := by
    have := Real.exp_one_lt_d9
    have := Real.exp_lt_exp.2 (show (1 / 4 : ℝ) < 1 by norm_num)
    linarith
  nlinarith

/-- `D = 0` with `u_R* = 1 / 4 > 0`: for `r_max = 10`, `K = d = g = k = σ = 1`, `m = 2`, `b = 4`,
`α_SS = α_SR = 1` and `α_RS = α_RR = α = (1 - e^{1/4} / 5) / 0.7 > 0`, so that `D = 0`, the
singular level is `u_R* = 1 / 4`, and every state `(x_S, x_R, 1 / 4)` with `x_S, x_R > 0` and
`x_S + x_R = 7 / 10` is an interior equilibrium. -/
example : let α := 10 / 7 * (1 - exp (1 / 4) / 5)
    let N : Model := ⟨10, 1, 1, 1, 4, 1, 2, 1, 1, 1, α, α⟩
    0 < α ∧ N.αSS * N.αRR - N.αSR * N.αRS = 0 ∧ N.singularLevel = 1 / 4 ∧
      ∀ xS : ℝ, 0 < xS → xS < 7 / 10 → N.field ![xS, 7 / 10 - xS, 1 / 4] = 0 := by
  intro α N
  have hA : ∀ xS : ℝ, 10 * exp (-(1 * (1 / 4))) * (1 - (α * xS + α * (7 / 10 - xS)) / 1) = 2 := by
    intro xS
    rw [one_mul, Real.exp_neg]
    have := Real.exp_pos (1 / 4)
    simp only [α]
    field_simp
    ring
  refine ⟨alpha_pos, by simp [N], ?_, fun xS _ _ ↦ ?_⟩
  · have : √((2 : ℝ) ^ 2 * 1 ^ 2 + 4 * 2 * 1 * 1 * 4) = 6 := by
      rw [show (2 : ℝ) ^ 2 * 1 ^ 2 + 4 * 2 * 1 * 1 * 4 = 6 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    simp only [Model.singularLevel, N, this]
    norm_num
  · have hd : deriv (fun v ↦ N.fitness v xS (7 / 10 - xS)) (1 / 4) = 0 := by
      rw [(hasDerivAt_fitness N xS (7 / 10 - xS) (v := 1 / 4) (by norm_num [N])).deriv]
      simp only [N]
      rw [hA]
      norm_num
    ext i
    fin_cases i
    · simp only [Model.field, N]
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply]
      ring
    · simp only [Model.field, Model.fitness, N]
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
      rw [hA]
      norm_num
    · change N.σ * deriv (fun v ↦ N.fitness v xS (7 / 10 - xS)) (1 / 4) = 0
      rw [hd, mul_zero]

/-- Lemma 1 with `u_R* > 0`: for `g = d = k = 1`, `m = 2` and `b = 4` (the other parameters `1`),
`u_R* = 1 / 4`, and the criterion `k² d g + k m g = 3 < 8 = m b` gives `u_R* > 0`. -/
example : (⟨1, 1, 1, 1, 4, 1, 2, 1, 1, 1, 1, 1⟩ : Model).singularLevel = 1 / 4 ∧
    0 < (⟨1, 1, 1, 1, 4, 1, 2, 1, 1, 1, 1, 1⟩ : Model).singularLevel := by
  have h := (⟨1, 1, 1, 1, 4, 1, 2, 1, 1, 1, 1, 1⟩ : Model).interior_equilibrium_spec
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨-, -, hpos, -, -⟩ := h
  refine ⟨?_, hpos.2 (by norm_num)⟩
  have : √((2 : ℝ) ^ 2 * 1 ^ 2 + 4 * 2 * 1 * 1 * 4) = 6 := by
    rw [show (2 : ℝ) ^ 2 * 1 ^ 2 + 4 * 2 * 1 * 1 * 4 = 6 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  simp only [Model.singularLevel, this]
  norm_num

/-- The sign rule of Lemma 1 is stated for `u ≥ 0`: for the parameters above, `u = -2 < u_R*`
has `Ξ(-2) = -27 / 49 < 0`. -/
example : (-(1 * 1) - 1 * 2 / (1 + 4 * (-2)) + 4 * 2 / (1 + 4 * (-2)) ^ 2 : ℝ) = -27 / 49 := by
  norm_num

end DomainsTest.Biology.CancerGenomics.DarwinianResistance
