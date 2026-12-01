/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Independence.SquaredNormSum
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.FinCases

/-!
# Tests for the second moment of a weighted sum of independent vectors

Enumerate four equiprobable outcomes for two independent coins, including a negative weight
and a zero-mean case. Also test aligned constant vectors and the empty family.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace MathlibExtTest.Probability.Independence

local notation "coin" => uniformOn (Set.univ : Set Bool)
local notation "coins" => Measure.pi (fun _ : Fin 2 ↦ coin)

private def shifted (i : Fin 2) (ω : Fin 2 → Bool) : ℝ := if ω i then 2 else 0

private def sign (i : Fin 2) (ω : Fin 2 → Bool) : ℝ := if ω i then 1 else -1

-- Compute the integral by summing the four outcomes, each of mass 1/4.
private theorem integral_coins (f : (Fin 2 → Bool) → ℝ) :
    (∫ ω, f ω ∂coins) = (f ![false, false] + f ![false, true] +
      f ![true, false] + f ![true, true]) / 4 := by
  classical
  have hmass (ω : Fin 2 → Bool) : (coins).real {ω} = (1 : ℝ) / 4 := by
    simp only [measureReal_def, Measure.pi_singleton, Fin.prod_univ_two, uniformOn_univ,
      Measure.count_singleton, Fintype.card_bool]
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [integral_fintype Integrable.of_finite]
  simp only [hmass, smul_eq_mul]
  calc
    _ = ∑ p : Bool × Bool, (1 / 4 : ℝ) * f ![p.1, p.2] :=
      Fintype.sum_equiv (finTwoArrowEquiv Bool) _ _ (fun ω ↦ by
        change (1 / 4 : ℝ) * f ω = (1 / 4 : ℝ) *
          f ((finTwoArrowEquiv Bool).symm ((finTwoArrowEquiv Bool) ω))
        rw [Equiv.symm_apply_apply])
    _ = _ := by simp only [Fintype.sum_prod_type, Fintype.sum_bool]; ring

private theorem shifted_moments (i : Fin 2) :
    (∫ ω, shifted i ω ∂coins) = 1 ∧ (∫ ω, ‖shifted i ω‖ ^ 2 ∂coins) = 2 := by
  simp only [integral_coins]
  fin_cases i <;> norm_num [shifted, Real.norm_eq_abs]

-- The sums with weights (1, 2) and (1, -2) are (0, 4, 2, 6) and (0, -4, 2, -2).
example :
    (∫ ω, ‖∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i • shifted i ω‖ ^ 2 ∂coins) = 14 ∧
    (∫ ω, ‖∑ i : Fin 2, (![1, -2] : Fin 2 → ℝ) i • shifted i ω‖ ^ 2 ∂coins) = 6 := by
  simp only [integral_coins]
  norm_num [Fin.sum_univ_two, shifted, Real.norm_eq_abs]

-- The centered signed sum has outcomes (1, -3, 3, -1); its variance is its second moment.
example : variance (fun ω ↦ ∑ i : Fin 2, (![1, -2] : Fin 2 → ℝ) i * sign i ω) coins = 5 := by
  rw [variance_eq_sub (MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 3
    (Filter.Eventually.of_forall fun ω ↦ by
      cases h0 : ω 0 <;> cases h1 : ω 1 <;>
        norm_num [Fin.sum_univ_two, sign, h0, h1, Real.norm_eq_abs]))]
  simp only [integral_coins]
  norm_num [Fin.sum_univ_two, sign]

-- With three aligned deterministic vectors and weights 1, l = ε = 1, the second moment is 9.
-- Omitting the cardinality in the mean term would give the false upper bound 6.
example : (∫ ω : Unit, ‖∑ _i : Fin 3, (1 : ℝ) • (fun _ : Unit ↦ (1 : ℝ)) ω‖ ^ 2
      ∂Measure.dirac ()) = 9 := by
  norm_num [Fin.sum_univ_succ, Real.norm_eq_abs]

-- The empty family has zero second moment even with negative bounds.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin 0 → Ω → ℝ) (z : Fin 0 → ℝ) :
    (∫ ω, ‖∑ i, z i • X i ω‖ ^ 2 ∂μ) = (-1 + (-2) * (Fintype.card (Fin 0) : ℝ)) *
      ∑ i, z i ^ 2 := by
  simp

-- Client check: apply the public theorem to the independent shifted coins with signed weights.
example : (∫ ω, ‖∑ i : Fin 2, (![1, -2] : Fin 2 → ℝ) i • shifted i ω‖ ^ 2 ∂coins) ≤ 20 := by
  have hLp (i : Fin 2) : MemLp (shifted i) 2 coins :=
    MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun ω ↦ by
        cases h : ω i <;> norm_num [shifted, h, Real.norm_eq_abs])
  have hIndep : iIndepFun shifted coins :=
    iIndepFun_pi (X := fun (_ : Fin 2) (b : Bool) ↦ if b then (2 : ℝ) else 0)
      (fun _ ↦ (measurable_of_finite _).aemeasurable)
  have h := integral_norm_sq_sum_smul_le hLp hIndep ![1, -2]
    (l := 2) (ε := 1) (fun i ↦ (shifted_moments i).2.le)
    (fun i ↦ by rw [(shifted_moments i).1]; norm_num)
  norm_num [Fin.sum_univ_two] at h ⊢
  exact h

end MathlibExtTest.Probability.Independence
