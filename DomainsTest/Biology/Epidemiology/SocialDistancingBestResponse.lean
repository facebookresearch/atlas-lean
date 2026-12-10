/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SocialDistancingBestResponse
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Epidemiology.SocialDistancingBestResponse`

A two-period instance with `r = 1`, `u_m = 0`, `u_M = 1`, `I^f = (1, 1)` and `ū = (3, 1/10)`, so
the ratios `ū_k / I^f_k` are `3` and `1/10`: `(1, 0)` is a best response for `b = 1`, with
threshold `1/10`, and `(1, 1)` is one for `b = 0`. Also a tie case with equal ratios, the exposure
value function at `A_M` and beyond both ends of `[A_m, A_M]`, an optimal action that is not
bang-bang when
the hypothesis of items (1), (4) and (5) fails, and a solution of the S-equation for the
reduction.
-/

open Set MeasureTheory Domains.Biology.Epidemiology.SocialDistancingBestResponse

namespace SocialDistancingBestResponseTest

-- The aggregates of the two-period instance.
noncomputable abbrev twoI : Fin 2 → ℝ := ![1, 1]
noncomputable abbrev twoUbar : Fin 2 → ℝ := ![3, 1 / 10]

/-- `(1, 0)` lies in `actionSet 0 1` and `(2, 0)` does not. -/
example : (![1, 0] : Fin 2 → ℝ) ∈ actionSet 0 1 ∧ (![2, 0] : Fin 2 → ℝ) ∉ actionSet 0 1 := by
  simp only [actionSet, Set.mem_univ_pi, Fin.forall_fin_two, Set.mem_Icc]
  norm_num

/-- The auxiliary cost of the action `(1, 0)` is `-e^{-1} - 3` for `b = 1`. -/
example : auxCost 1 1 twoI twoUbar ![1, 0] = -Real.exp (-1) - 3 := by
  simp [auxCost, Fin.sum_univ_two]

/-- The threshold `1/10` plays `u_M` in the first period (ratio `3`) and `u_m` in the second
(ratio `1/10`, not above the threshold). -/
example : thresholdAction 0 1 (1 / 10) twoI twoUbar = ![1, 0] := by
  funext k
  fin_cases k <;> norm_num [thresholdAction]

/-- The piecewise-constant action of the decision times `0 < 1 < 2`. -/
example : piecewiseAction ![0, 1, 2] ![5, 7] (1 / 2) = 5 ∧
    piecewiseAction ![0, 1, 2] ![5, 7] (3 / 2) = 7 ∧ piecewiseAction ![0, 1, 2] ![5, 7] 3 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [piecewiseAction, Fin.sum_univ_two, Set.indicator, Set.mem_Ico]

-- The hypotheses of the main theorem for the two-period instance.
theorem two_hyp : (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 ∧ ∀ k, 0 < twoI k := by
  refine ⟨one_pos, zero_le_one, fun k => ?_⟩
  fin_cases k <;> norm_num [twoI]

-- The action `(1, 0)` is feasible for the two-period instance.
theorem two_mem : (![1, 0] : Fin 2 → ℝ) ∈ actionSet 0 1 := by
  simp only [actionSet, Set.mem_univ_pi, Fin.forall_fin_two, Set.mem_Icc]
  norm_num

-- `(1, 0)` is a best response of the two-period instance for `b = 1`, by Corollary 1.
theorem two_isMinOn :
    IsMinOn (auxCost 1 1 twoI twoUbar) (actionSet 0 1) ![1, 0] := by
  obtain ⟨hr, hu, hI⟩ := two_hyp
  obtain ⟨-, -, -, -, -, -, -, -, hcor1, -, -⟩ :=
    bestResponse_bangBang_threshold (ubar := twoUbar) hr hu hI
  have hcor := hcor1 1 zero_le_one (1 / 10) (by simp [twoI, twoUbar])
  have hthr : ∀ μ : ℝ, thresholdAction 0 1 μ twoI twoUbar =
      ![if μ < 3 then 1 else 0, if μ < 1 / 10 then 1 else 0] := by
    intro μ
    funext k
    fin_cases k <;> norm_num [thresholdAction]
  have he1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have he2 : 1 / 3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_three]
  have he3 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
    rw [← Real.exp_add]; norm_num
  have h110 : thresholdAction 0 1 (1 / 10) twoI twoUbar = ![1, 0] := by
    rw [hthr]; norm_num
  rw [h110] at hcor
  refine (hcor fun μ hμ => ?_).2
  rw [hthr]
  simp only [twoI, twoUbar, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
    Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hμ
  rcases hμ with rfl | rfl | rfl
  · norm_num [auxCost, Fin.sum_univ_two]
    nlinarith
  · norm_num [auxCost, Fin.sum_univ_two]
    nlinarith [Real.exp_pos (-1)]
  · norm_num [auxCost, Fin.sum_univ_two]

/-- Item (5): the best response `(1, 0)` for `b = 1` follows a threshold rule in the ratios. -/
example : ∃ lam : ℝ, ∀ k, (twoUbar k / twoI k ≤ lam → (![1, 0] : Fin 2 → ℝ) k = 0) ∧
    (lam < twoUbar k / twoI k → (![1, 0] : Fin 2 → ℝ) k = 1) := by
  obtain ⟨hr, hu, hI⟩ := two_hyp
  obtain ⟨-, -, -, -, -, -, -, h5, -, -, -⟩ :=
    bestResponse_bangBang_threshold (ubar := twoUbar) hr hu hI
  exact h5 1 zero_le_one (Or.inl one_pos) _ two_mem two_isMinOn

/-- `(1, 1)` is a best response of the two-period instance for `b = 0`, by Corollary 1 with the
candidate `λ' = 0`. -/
example : IsMinOn (auxCost 1 0 twoI twoUbar) (actionSet 0 1) ![1, 1] := by
  obtain ⟨hr, hu, hI⟩ := two_hyp
  obtain ⟨-, -, -, -, -, -, -, -, hcor1, -, -⟩ :=
    bestResponse_bangBang_threshold (ubar := twoUbar) hr hu hI
  have hcor := hcor1 0 le_rfl 0 (by simp)
  have hthr : ∀ μ : ℝ, thresholdAction 0 1 μ twoI twoUbar =
      ![if μ < 3 then 1 else 0, if μ < 1 / 10 then 1 else 0] := by
    intro μ
    funext k
    fin_cases k <;> norm_num [thresholdAction]
  have h0 : thresholdAction 0 1 0 twoI twoUbar = ![1, 1] := by
    rw [hthr]; norm_num
  rw [h0] at hcor
  refine (hcor fun μ hμ => ?_).2
  rw [hthr]
  simp only [twoI, twoUbar, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
    Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hμ
  rcases hμ with rfl | rfl | rfl <;> norm_num [auxCost, Fin.sum_univ_two]

/-- Proposition 2: for every `b₁ ∈ [0, 1)`, every best response for `b₁` dominates `(1, 0)`, a best
response for `b = 1`, coordinatewise and has at least its exposure. -/
example (b₁ : ℝ) (hb₁ : 0 ≤ b₁) (hb : b₁ < 1) (u₁ : Fin 2 → ℝ) (hu₁ : u₁ ∈ actionSet 0 1)
    (hmin : IsMinOn (auxCost 1 b₁ twoI twoUbar) (actionSet 0 1) u₁) :
    1 * ∑ k, (![1, 0] : Fin 2 → ℝ) k * twoI k ≤ 1 * ∑ k, u₁ k * twoI k ∧ ![1, 0] ≤ u₁ := by
  obtain ⟨hr, hu, hI⟩ := two_hyp
  obtain ⟨-, -, -, -, -, -, -, -, -, hp2, -⟩ :=
    bestResponse_bangBang_threshold (ubar := twoUbar) hr hu hI
  exact hp2 b₁ 1 u₁ ![1, 0] hb₁ hb hu₁ two_mem hmin two_isMinOn

/-- A tie: with `I^f = (1, 2)` and `ū = (1, 2)` both ratios are `1`, so every best response for
`b = 1` plays the same action in both periods (item (5)). -/
example (u : Fin 2 → ℝ) (hu : u ∈ actionSet 0 1)
    (hmin : IsMinOn (auxCost 1 1 ![1, 2] ![1, 2]) (actionSet 0 1) u) : u 0 = u 1 := by
  have hI : ∀ k, (0 : ℝ) < (![1, 2] : Fin 2 → ℝ) k := fun k => by fin_cases k <;> norm_num
  obtain ⟨-, -, -, -, -, -, -, h5, -, -, -⟩ :=
    bestResponse_bangBang_threshold (ubar := ![1, 2]) one_pos zero_le_one hI
  obtain ⟨lam, hlam⟩ := h5 1 zero_le_one (Or.inl one_pos) u hu hmin
  have h0 := hlam 0
  have h1 := hlam 1
  norm_num at h0 h1
  by_cases h : 1 ≤ lam
  · rw [h0.1 h, h1.1 h]
  · rw [not_le] at h
    rw [h0.2 h, h1.2 h]

/-- Item (3): the exposure value function is `⊤` beyond `A_M = 2` and below `A_m = 0`. -/
example : exposureValue 1 0 1 twoI twoUbar 3 = ⊤ ∧ exposureValue 1 0 1 twoI twoUbar (-1) = ⊤ := by
  obtain ⟨hr, hu, hI⟩ := two_hyp
  obtain ⟨-, -, -, -, h, -, -, -, -, -, -⟩ :=
    bestResponse_bangBang_threshold (ubar := twoUbar) hr hu hI
  refine ⟨h 3 ?_, h (-1) ?_⟩ <;> norm_num [twoI, Fin.sum_univ_two]

/-- At `A_M = 2` the only feasible action is `(1, 1)`, so the exposure value is `-31/10`. -/
example : exposureValue 1 0 1 twoI twoUbar 2 = ((-(31 / 10) : ℝ) : EReal) := by
  apply le_antisymm
  · refine iInf₂_le_of_le ![1, 1] ⟨by
      simp only [actionSet, Set.mem_univ_pi, Fin.forall_fin_two, Set.mem_Icc]; norm_num,
      by norm_num [twoI, Fin.sum_univ_two]⟩ ?_
    norm_num [twoUbar, Fin.sum_univ_two]
  · refine le_iInf₂ fun u hu => EReal.coe_le_coe_iff.2 ?_
    obtain ⟨hmem, hsum⟩ := hu
    simp only [actionSet, Set.mem_univ_pi, Fin.forall_fin_two, Set.mem_Icc] at hmem
    simp only [twoI, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
    simp only [twoUbar, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : u 0 = 1 := by linarith
    have h1 : u 1 = 1 := by linarith
    rw [h0, h1]
    norm_num

/-- The reduction of `J_i` is not vacuous: with `r = 1`, one decision interval `[0, 1]`, constant
aggregates `I_f = ū = 1` and `S(τ) = S₀ e^{-u₀ τ}`, which solves the S-equation, the cost
`G (1 - S(1)) - s ∫₀¹ u ū` equals `G + s J̃(u)` with `b = S₀ G / s`, for `s > 0` and every action
`u ∈ [0, 1]`. -/
example (S₀ G s : ℝ) (hs : 0 < s) (u : Fin 1 → ℝ) (hu : u ∈ actionSet 0 1) :
    G * (1 - S₀ * Real.exp (-(u 0 * 1))) -
        s * ∫ τ in (0 : ℝ)..1, piecewiseAction ![0, 1] u τ * 1 =
      G + s * auxCost 1 (S₀ * G / s) ![1] ![1] u := by
  have hI : ∀ k, (0 : ℝ) < (![1] : Fin 1 → ℝ) k := fun k => by fin_cases k; norm_num
  have ht : StrictMono (![0, 1] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hpw : ∀ (v : Fin 1 → ℝ), ∀ τ ∈ Ioo (0 : ℝ) 1, piecewiseAction ![0, 1] v τ = v 0 := by
    intro v τ hτ
    simp [piecewiseAction, Set.indicator, Set.mem_Ico, hτ.1.le, hτ.2]
  obtain ⟨hred₀, -, -, -, -, -, -, -, -, -, -⟩ :=
    bestResponse_bangBang_threshold (ubar := ![1]) one_pos zero_le_one hI
  have hred := hred₀ ![0, 1] (fun _ => 1) (fun _ => 1) G s S₀
    (fun v τ => S₀ * Real.exp (-(v 0 * τ))) ht hs
    (fun k => by fin_cases k; simp) (fun k => by fin_cases k; simp)
    (fun _ => continuousOn_const) (fun _ => intervalIntegrable_const)
    (fun _ => intervalIntegrable_const) (fun v _ => ⟨by simp, by fun_prop, fun k τ hτ => by
      fin_cases k
      rw [hpw v τ hτ]
      have := ((hasDerivAt_id τ).const_mul (v 0)).neg.exp.const_mul S₀
      convert this using 1 <;> simp; ring⟩)
  obtain ⟨hcost, -⟩ := hred
  obtain ⟨-, -, hJ⟩ := hcost u hu
  simpa [hpw] using hJ

/-- The hypothesis "`b > 0` or every `ū_k ≠ 0`" of items (1), (4) and (5) is needed: for `b = 0`
and `ū = 0` the auxiliary cost is constant, so the action `1/2`, which is not bang-bang, is
optimal. -/
example : IsMinOn (auxCost 1 0 ![1] ![0]) (actionSet 0 1) ![1 / 2] ∧
    ¬ ((![1 / 2] : Fin 1 → ℝ) 0 = 0 ∨ (![1 / 2] : Fin 1 → ℝ) 0 = 1) := by
  refine ⟨isMinOn_iff.2 fun v _ => by simp [auxCost], by norm_num⟩

end SocialDistancingBestResponseTest
