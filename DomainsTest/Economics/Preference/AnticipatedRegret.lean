/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Preference.AnticipatedRegret.Identification
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two-prize fixtures for normalized regret -/

open Set MeasureTheory
open scoped ENNReal
open Domains.Economics.AnticipatedRegret
open MathlibExt.Economics.LotteryMenu MathlibExt.Economics.MenuSupportFunctionsWanted

private noncomputable def s : ℝ := Real.sqrt (1 / 2)

private theorem hs : 0 < s := Real.sqrt_pos.2 (by norm_num)

private theorem hs_sq : s ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)

private noncomputable def plusTaste : tangentSphere (Fin 2) := by
  refine ⟨![s, -s], ?_, ?_⟩
  · change ∑ i : Fin 2, (![s, -s] : Fin 2 → ℝ) i = 0
    simp [Fin.sum_univ_two]
  · change ∑ i : Fin 2, (![s, -s] : Fin 2 → ℝ) i ^ 2 = 1
    simp [Fin.sum_univ_two, hs_sq]
    norm_num

private noncomputable def minusTaste : tangentSphere (Fin 2) := by
  refine ⟨![-s, s], ?_, ?_⟩
  · change ∑ i : Fin 2, (![-s, s] : Fin 2 → ℝ) i = 0
    simp [Fin.sum_univ_two]
  · change ∑ i : Fin 2, (![-s, s] : Fin 2 → ℝ) i ^ 2 = 1
    simp [Fin.sum_univ_two, hs_sq]
    norm_num

private noncomputable def atomic (w : ℝ) : Measure (tangentSphere (Fin 2)) :=
  (ENNReal.ofReal w) • Measure.dirac plusTaste + (ENNReal.ofReal (1-w)) • Measure.dirac minusTaste

private noncomputable def rep (w K : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1) (hK : 0 ≤ K) :
    Representation (Fin 2) where
  μ := atomic w
  probability := ⟨by
    simp only [atomic, add_apply, smul_apply, Measure.dirac_apply_of_mem,
      Set.mem_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hw (sub_nonneg.mpr hw'), add_sub_cancel, ENNReal.ofReal_one]⟩
  K := K
  nonneg := hK

private theorem integral_atomic (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (f : tangentSphere (Fin 2) → ℝ) :
    (∫ u, f u ∂atomic w) = w * f plusTaste + (1-w) * f minusTaste := by
  unfold atomic
  have hi (u : tangentSphere (Fin 2)) (a : ℝ) :
      Integrable f (ENNReal.ofReal a • Measure.dirac u) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure (hi _ _) (hi _ _), integral_smul_measure, integral_smul_measure]
  simp [integral_dirac, ENNReal.toReal_ofReal hw, ENNReal.toReal_ofReal (sub_nonneg.mpr hw')]

private def p₀ : Fin 2 → ℝ := ![1, 0]
private def p₁ : Fin 2 → ℝ := ![0, 1]

private theorem p₀_mem : p₀ ∈ lotterySimplex (Fin 2) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num [p₀]
  · norm_num [p₀, Fin.sum_univ_two]

private theorem p₁_mem : p₁ ∈ lotterySimplex (Fin 2) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num [p₁]
  · norm_num [p₁, Fin.sum_univ_two]

private def pairMenu : Menu (Fin 2) := by
  refine ⟨{p₀, p₁}, ⟨p₀, by simp⟩, ?_, ?_⟩
  · simpa only [Set.singleton_union] using
      (isClosed_singleton (x := p₀)).union (isClosed_singleton (x := p₁))
  · intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | h
    · exact p₀_mem
    · rw [Set.mem_singleton_iff] at h
      exact h ▸ p₁_mem

private theorem support_pair (u : Fin 2 → ℝ) :
    supportFunction (Fin 2) pairMenu.carrier u = max (u 0) (u 1) := by
  change sSup (payoff u '' {p₀, p₁}) = _
  rw [Set.image_insert_eq, Set.image_singleton, csSup_pair]
  change max (payoff u p₀) (payoff u p₁) = _
  simp [payoff, p₀, p₁, Fin.sum_univ_two]

private noncomputable def r (K : ℝ) (hK : 0 ≤ K) :=
  rep (3 / 4) K (by norm_num) (by norm_num) hK

private theorem mean_r (K : ℝ) (hK : 0 ≤ K) : meanUtility (r K hK) = ![s / 2, -s / 2] := by
  funext i
  change (∫ u : tangentSphere (Fin 2), u.val i ∂atomic (3 / 4)) = _
  rw [integral_atomic _ (by norm_num) (by norm_num)]
  fin_cases i <;> simp [plusTaste, minusTaste] <;> ring

private theorem flex_rep (w K : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1) (hK : 0 ≤ K) :
    flexibility (rep w K hw hw' hK) pairMenu = s := by
  change (∫ u : tangentSphere (Fin 2), supportFunction (Fin 2) pairMenu.carrier u.val
    ∂atomic w) = s
  rw [integral_atomic w hw hw', support_pair, support_pair]
  change w * max s (-s) + (1 - w) * max (-s) s = s
  rw [max_eq_left (by linarith [hs]), max_eq_right (by linarith [hs])]
  ring

private theorem flex_r (K : ℝ) (hK : 0 ≤ K) : flexibility (r K hK) pairMenu = s :=
  flex_rep _ _ _ _ _

private theorem regret_r (K : ℝ) (hK : 0 ≤ K) : regret (r K hK) pairMenu = K * (s / 2) := by
  rw [regret_eq, flex_r, support_pair, mean_r]
  change K * (s - max (s/2) (-s/2)) = _
  rw [max_eq_left (by linarith [hs])]
  ring

-- With three quarters on the first taste, commitment is s/2 but the loss is 3s/2.
-- Maximizing in each state separately, omitting K, or reversing the loss gives a different answer.
example : commitment (r 3 (by norm_num)) p₀ = s/2 ∧
    regret (r 3 (by norm_num)) pairMenu = 3 * (s/2) ∧ value (r 3 (by norm_num)) pairMenu = -s := by
  refine ⟨?_, regret_r _ _, ?_⟩
  · rw [commitment_eq_payoff, mean_r]
    simp [payoff, p₀, Fin.sum_univ_two]
  · rw [value_eq, regret_r, support_pair, mean_r]
    change max (s/2) (-s/2) - 3 * (s/2) = -s
    rw [max_eq_left (by linarith [hs])]
    ring

-- A singleton has no regret, and the uniform singleton fixes the additive intercept.
example : value (r 3 (by norm_num)) (singleton (uniformLottery (Fin 2)) uniform_mem) = 0 :=
  (value_singleton _ _ _).trans (commitment_uniform _)

-- Identical commitment alone does not give the same menu preference.
-- The nonzero first prize forces the common scale to be one, which cannot rescale zero regret.
example : ¬ SamePreference (r 0 le_rfl) (r 3 (by norm_num)) := by
  intro h
  obtain ⟨a, _, hm, hr⟩ := (samePreference_iff_common_scale_vector _ _).mp h
  have h0 := congrFun hm 0
  simp only [mean_r, Pi.smul_apply, smul_eq_mul] at h0
  change s / 2 = a * (s / 2) at h0
  have he : a * (s / 2) = 1 * (s / 2) := by simpa only [one_mul] using h0.symm
  have ha : a = 1 := mul_right_cancel₀ (ne_of_gt (by linarith [hs] : 0 < s / 2)) he
  have hR := hr pairMenu
  rw [regret_r, regret_r, ha, zero_mul, mul_zero] at hR
  linarith [hs]

-- Both components are nonzero: commitment scales by 3/2, but regret scales by 1/2.
-- The forward identification result rules out equivalence, and the rankings actually reverse.
example : let R := r 3 (by norm_num)
    let S := rep (7 / 8) 3 (by norm_num) (by norm_num) (by norm_num)
    ¬ SamePreference R S ∧
      value R pairMenu < value R (singleton p₁ p₁_mem) ∧
      value S (singleton p₁ p₁_mem) < value S pairMenu := by
  intro R S
  have hRm : meanUtility R = ![s / 2, -(s / 2)] := by
    simpa only [neg_div] using mean_r 3 (by norm_num)
  have hSm : meanUtility S = ![3 * s / 4, -(3 * s / 4)] := by
    funext i
    change (∫ u : tangentSphere (Fin 2), u.val i ∂atomic (7 / 8)) = _
    rw [integral_atomic _ (by norm_num) (by norm_num)]
    fin_cases i <;> simp [plusTaste, minusTaste] <;> ring
  have hRr : regret R pairMenu = 3 * (s / 2) := regret_r _ _
  have hSf : flexibility S pairMenu = s := flex_rep _ _ _ _ _
  have hSr : regret S pairMenu = 3 * s / 4 := by
    rw [regret_eq, hSf, support_pair, hSm]
    change 3 * (s - max (3 * s / 4) (-(3 * s / 4))) = _
    rw [max_eq_left (by linarith [hs])]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨a, _, hm, hr⟩ := (samePreference_iff_common_scale_vector R S).mp h
    have hc := congrFun hm 0
    rw [hSm, hRm] at hc
    change 3 * s / 4 = a * (s / 2) at hc
    have hl := hr pairMenu
    rw [hSr, hRr] at hl
    nlinarith only [hs, hc, hl]
  · rw [value_eq R pairMenu, hRr, support_pair, hRm, value_singleton, commitment_eq_payoff, hRm]
    change max (s / 2) (-(s / 2)) - 3 * (s / 2) < payoff ![s / 2, -(s / 2)] p₁
    rw [max_eq_left (by linarith [hs])]
    simp [payoff, p₁, Fin.sum_univ_two]
    linarith only [hs]
  · rw [value_singleton, commitment_eq_payoff, value_eq S pairMenu, hSr, support_pair, hSm]
    change payoff ![3 * s / 4, -(3 * s / 4)] p₁ <
      max (3 * s / 4) (-(3 * s / 4)) - 3 * s / 4
    rw [max_eq_left (by linarith [hs])]
    simp [payoff, p₁, Fin.sum_univ_two]
    linarith only [hs]

-- The nonconvex two-point menu has the same support as its equally weighted Minkowski self-mixture.
example (u : Fin 2 → ℝ) :
    supportFunction (Fin 2) (mix pairMenu pairMenu (1/2) (by norm_num) (by norm_num)).carrier u =
      max (u 0) (u 1) := by
  rw [support_mix, support_pair]
  ring

-- Without regret, the same heterogeneous tastes choose the best commitment value.
example : value (r 0 le_rfl) pairMenu = s/2 := by
  rw [value_eq, regret_r, support_pair, mean_r, zero_mul, sub_zero]
  change max (s/2) (-s/2) = _
  exact max_eq_left (by linarith [hs])

-- Different commitment vectors can induce the same menu order at a nonunit scale.
example : SamePreference (r 0 le_rfl) (rep 1 0 (by norm_num) le_rfl le_rfl) := by
  apply (samePreference_iff_common_scale_vector _ _).mpr
  refine ⟨2, by norm_num, ?_, ?_⟩
  · rw [mean_r]
    funext i
    change (∫ u : tangentSphere (Fin 2), u.val i ∂atomic 1) = _
    rw [integral_atomic _ (by norm_num) le_rfl]
    fin_cases i <;> simp [plusTaste, minusTaste, Pi.smul_apply, smul_eq_mul] <;> ring
  · intro A
    simp [regret_eq, r, rep]

-- Balanced tastes and zero penalty make every menu value zero, not only singletons.
example (A : Menu (Fin 2)) : value (rep (1/2) 0 (by norm_num) (by norm_num) le_rfl) A = 0 := by
  let R := rep (1/2) 0 (by norm_num) (by norm_num) le_rfl
  have hm : meanUtility R = 0 := by
    funext i
    change (∫ u : tangentSphere (Fin 2), u.val i ∂atomic (1/2)) = _
    rw [integral_atomic _ (by norm_num) (by norm_num)]
    fin_cases i <;> simp [plusTaste, minusTaste] <;> ring
  obtain ⟨p, _, hp, _⟩ := support_attained A (meanUtility R)
  change value R A = 0
  rw [value_eq, regret_eq, hp, hm]
  simp [R, rep, payoff]
