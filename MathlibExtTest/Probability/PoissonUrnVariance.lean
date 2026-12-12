/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PoissonUrnVariance
import MathlibExt.Probability.Distributions.PoissonKernel
import Mathlib.Tactic

/-!
# A dependent pair and an infinite alphabet

Duplicating the same Poisson observation in two boxes leaves the means unchanged but doubles
the variance relative to two independent boxes with those marginals. Positive exposure and
summable intensities, on their own, do not make the variance summable over exposure doublings.
-/

noncomputable section

namespace MathlibExtTest.PoissonUrnVariance

open MeasureTheory ProbabilityTheory ProbabilityTheory.PoissonUrn Finset Real
open scoped NNReal ENNReal

private def r : ℝ≥0 := ⟨Real.log 2, Real.log_nonneg (by norm_num)⟩
private def p (i : ℕ) : ℝ≥0 := if i < 2 then r else 0
private def C (i n : ℕ) := if i < 2 then n else 0
private def I (n : ℕ) : ℝ := if n = 0 then 0 else 1

private lemma half : exp (-(r : ℝ)) = 1 / 2 := by
  rw [Real.exp_neg, show (r : ℝ) = Real.log 2 from rfl, Real.exp_log (by norm_num)]; norm_num

private lemma expected : (∫ n, I n ∂poissonMeasure r) = 1 / 2 := by
  let A := ({0} : Set ℕ)ᶜ
  have eq : I = A.indicator (fun _ ↦ (1 : ℝ)) := by
    funext n; by_cases h : n = 0 <;> simp [I, A, h]
  rw [eq]; change (∫ n, (({0} : Set ℕ)ᶜ.indicator 1) n ∂poissonMeasure r) = _
  rw [integral_indicator_one (measurableSet_singleton 0).compl,
    probReal_compl_eq_one_sub (measurableSet_singleton 0), poissonMeasure_real_singleton]
  norm_num [half]

private lemma lp : MemLp I 2 (poissonMeasure r) :=
  MemLp.of_bound (by exact .of_discrete) 1 (.of_forall fun n ↦ by unfold I; split <;> norm_num)

private lemma actual : boxCount C {0}ᶜ = (fun n ↦ 2 * I n) := by
  funext n; rw [boxCount, tsum_eq_sum (s := range 2) (fun i hi ↦ by
    simp [C, show ¬ i < 2 from fun h ↦ hi (mem_range.mpr h)])]
  rw [sum_range_succ, sum_range_succ, sum_range_zero]
  by_cases z : n = 0 <;> norm_num [C, I, Set.indicator_apply, z]

private lemma prediction : varianceProfile p 1 = 1 / 2 := by
  rw [varianceProfile, tsum_eq_sum (s := range 2) (fun i hi ↦ by
    simp [p, show ¬ i < 2 from fun h ↦ hi (mem_range.mpr h)])]
  norm_num [p, sum_range_succ, half]

example : (∀ i, HasLaw (C i) (poissonMeasure (1 * p i)) (poissonMeasure r)) ∧
    (∫ n, boxCount C {0}ᶜ n ∂poissonMeasure r) = 1 ∧
    variance (boxCount C {0}ᶜ) (poissonMeasure r) = 1 ∧ varianceProfile p 1 = 1 / 2 := by
  refine ⟨fun i ↦ ?_, ?_, ?_, prediction⟩
  · by_cases h : i < 2
    · rw [show C i = id from funext (fun _ ↦ ite_eq_left h), show 1 * p i = r by simp [p, h]]
      exact (MeasurePreserving.id (poissonMeasure r)).hasLaw
    · rw [show C i = (fun _ ↦ 0) from funext (fun _ ↦ ite_eq_right h),
        show 1 * p i = 0 by simp [p, h], poissonMeasure_zero]
      exact ⟨by fun_prop, by rw [Measure.map_const, measure_univ, one_smul]⟩
  · rw [actual, integral_const_mul, expected]; norm_num
  · rw [actual, variance_const_mul, variance_eq_sub lp]
    have sq : I ^ 2 = I := by ext n; by_cases h : n = 0 <;> simp [I, h]
    rw [sq, expected]; norm_num

-- Marginal Poisson laws with summable rates already imply finite observed support.
-- In particular, no independence or unit total rate is required for this step.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {C : ℕ → Ω → ℕ} {m : ℕ → ℝ≥0}
    {t : ℝ≥0} (hm : HasSum (fun j ↦ (m j : ℝ)) (t : ℝ))
    (hC : ∀ j, HasLaw (C j) (poissonMeasure (m j)) P) :
    ∀ᵐ ω ∂P, Function.HasFiniteSupport (fun j ↦ C j ω) :=
  ae_finite_occupied hm.summable hC

-- The doubling series for the independent two-box profile recovers the one expected box
-- not yet occupied. This tests the profile itself, without the duplicated sampling above.
example : HasSum (fun k : ℕ ↦ varianceProfile p (2 ^ k)) 1 := by
  have hr : r ≠ 0 := by
    have h : 0 < (r : ℝ) := Real.log_pos (by norm_num)
    exact_mod_cast h.ne'
  have support : Function.support p = (range 2 : Finset ℕ) := by
    ext i; by_cases h : i < 2 <;> simp [Function.mem_support, p, h, hr]
  have fin : (Function.support p).Finite := support ▸ (range 2).finite_toSet
  have card : fin.toFinset = range 2 := by ext; simp [support]
  have m : discovery p 1 = 1 := by
    rw [discovery, tsum_eq_sum (s := range 2) (fun i hi ↦ by
      simp [p, show ¬ i < 2 from fun h ↦ hi (mem_range.mpr h)])]
    norm_num [sum_range_succ, p, half]
  have H := hasSum_doubling_of_finite p fin (t := 1) (by norm_num)
  norm_num [card, m] at H; exact H

-- Despite finite total rate, infinitely many active boxes force divergent upward dyadic sums.
example (t : ℝ≥0) (ht : 0 < t) :
    ¬ Summable (fun n : ℕ ↦ varianceProfile (fun j : ℕ ↦ (1 / 2 : ℝ≥0) ^ j) (t * 2 ^ n)) := by
  rw [summable_doubling_iff _ (by
    simpa using summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) ht]
  simpa [Function.support] using (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)

end MathlibExtTest.PoissonUrnVariance
