/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Privacy.MeasureRenyiDifferentialPrivacy
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Tests for the measure-level reading of finite Rényi divergence
-/

@[expose] public section

open MeasureTheory MathlibExt.InformationTheory CSLibExt.Privacy.RenyiDifferentialPrivacy
open scoped ENNReal NNReal

namespace CSLibExtTest.Privacy.MeasureRenyiDifferentialPrivacyTests

/-- The law on `Bool` with mass `a` at `true` and `b` at `false`. -/
noncomputable def coin (a b : ℝ≥0) (h : a + b = 1) : PMF Bool :=
  PMF.ofFintype (fun x => ((cond x a b : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, ← ENNReal.coe_add, h,
      ENNReal.coe_one])

theorem coin_toReal (a b : ℝ≥0) (h : a + b = 1) (x : Bool) :
    (coin a b h x).toReal = ((cond x a b : ℝ≥0) : ℝ) := by
  simp [coin]
/-- Masses `1/2, 1/2`. -/
noncomputable def P : PMF Bool := coin (1 / 2) (1 / 2) (by norm_num)

/-- Masses `1/4, 3/4`. -/
noncomputable def Q : PMF Bool := coin (1 / 4) (3 / 4) (by norm_num)

theorem support_P_Q : Support P Q := fun x _ h => by
  have := congrArg ENNReal.toReal h
  rw [Q, coin_toReal] at this
  cases x <;> norm_num at this

/-- `(1/2)² / (1/4) + (1/2)² / (3/4) = 4/3`. -/
theorem renyiMomentReal_P_Q : renyiMomentReal P Q 2 = 4 / 3 := by
  have hPt : (P true).toReal = 1 / 2 := by simp only [P, coin_toReal, Bool.cond_true]; norm_num
  have hPf : (P false).toReal = 1 / 2 := by
    simp only [P, coin_toReal, Bool.cond_false]; norm_num
  have hQt : (Q true).toReal = 1 / 4 := by simp only [Q, coin_toReal, Bool.cond_true]; norm_num
  have hQf : (Q false).toReal = 3 / 4 := by
    simp only [Q, coin_toReal, Bool.cond_false]; norm_num
  have hexp : (2 : ℝ) - 1 = 1 := by norm_num
  simp only [renyiMomentReal, Fintype.sum_bool, hPt, hPf, hQt, hQf, hexp, Real.rpow_two,
    Real.rpow_one]
  norm_num
/-! ### Full support, order 2: finite, nonzero values on both sides -/

example : RenyiDivergence.renyiMoment P.toMeasure Q.toMeasure 2 = ENNReal.ofReal (4 / 3) := by
  rw [renyiMoment_toMeasure_of_support support_P_Q (by norm_num), renyiMomentReal_P_Q]
example :
    (RenyiDivergence.renyiMoment P.toMeasure Q.toMeasure 2 : EReal) = ((4 / 3 : ℝ) : EReal) := by
  rw [coe_renyiMoment_toMeasure, renyiMoment_of_support support_P_Q (by norm_num),
    renyiMomentReal_P_Q]
example :
    RenyiDivergence.renyiDiv P.toMeasure Q.toMeasure 2 = ((Real.log (4 / 3) : ℝ) : EReal) := by
  rw [renyiDiv_toMeasure, renyiDiv_of_support support_P_Q (by norm_num)]
  simp only [renyiDivReal, renyiMomentReal_P_Q]
  norm_num
/-! ### Partial support: `P` vanishes where `Q` does not -/

theorem support_pure_P : Support (PMF.pure true) P := fun x _ h => by
  have := congrArg ENNReal.toReal h
  rw [P, coin_toReal] at this
  cases x <;> norm_num at this

/-- `1² / (1/2) + 0² / (1/2) = 2`. -/
example : RenyiDivergence.renyiDiv (PMF.pure true).toMeasure P.toMeasure 2 =
    ((Real.log 2 : ℝ) : EReal) := by
  rw [renyiDiv_toMeasure, renyiDiv_of_support support_pure_P (by norm_num)]
  have hmem : renyiMomentReal (PMF.pure true) P 2 = 2 := by
    have hPt : (P true).toReal = 1 / 2 := by
      simp only [P, coin_toReal, Bool.cond_true]; norm_num
    have hPf : (P false).toReal = 1 / 2 := by
      simp only [P, coin_toReal, Bool.cond_false]; norm_num
    have hexp : (2 : ℝ) - 1 = 1 := by norm_num
    simp only [renyiMomentReal, Fintype.sum_bool, PMF.pure_apply_self,
      PMF.pure_apply_of_ne _ _ (show (false : Bool) ≠ true by decide), hPt, hPf, hexp,
      ENNReal.toReal_one, ENNReal.toReal_zero, Real.rpow_two, Real.rpow_one]
    norm_num
  simp only [renyiDivReal, hmem]
  norm_num
/-! ### A zero of `Q` on support -/

/-- The finite formula's `0 ^ α / 0 ^ (α - 1)` term is `0`: `1² / 1 + 0² / 0 = 1`. -/
theorem renyiMomentReal_pure_pure : renyiMomentReal (PMF.pure true) (PMF.pure true) 2 = 1 := by
  have hexp : (2 : ℝ) - 1 = 1 := by norm_num
  simp only [renyiMomentReal, Fintype.sum_bool, PMF.pure_apply_self,
    PMF.pure_apply_of_ne _ _ (show (false : Bool) ≠ true by decide), hexp, ENNReal.toReal_one,
    ENNReal.toReal_zero, Real.rpow_two, Real.rpow_one, div_zero]
  norm_num
/-- The bridge and the measure-level self-moment `μ univ = 1` give the same value there. -/
example : RenyiDivergence.renyiMoment (PMF.pure true).toMeasure (PMF.pure true).toMeasure 2 =
    1 := by
  rw [renyiMoment_toMeasure_of_support (fun _ h => h) (by norm_num), renyiMomentReal_pure_pure,
    ENNReal.ofReal_one]
example : RenyiDivergence.renyiMoment (PMF.pure true).toMeasure (PMF.pure true).toMeasure 2 =
    1 := by
  rw [RenyiDivergence.renyiMoment_self _ (by norm_num), measure_univ]
/-! ### Off support: `⊤` on both sides, at every order -/

theorem not_support_pure : ¬ Support (PMF.pure true) (PMF.pure false) := fun h =>
  h true (by simp) (by simp)

example : ¬ (PMF.pure true).toMeasure ≪ (PMF.pure false).toMeasure := by
  rw [← support_iff_absolutelyContinuous]
  exact not_support_pure
example : RenyiDivergence.renyiMoment (PMF.pure true).toMeasure (PMF.pure false).toMeasure 2 =
    ∞ := by
  apply RenyiDivergence.renyiMoment_of_not_ac
  rw [← support_iff_absolutelyContinuous]
  exact not_support_pure
example : RenyiDivergence.renyiDiv (PMF.pure true).toMeasure (PMF.pure false).toMeasure 2 = ⊤ := by
  apply RenyiDivergence.renyiDiv_of_not_ac
  rw [← support_iff_absolutelyContinuous]
  exact not_support_pure
example : RenyiDivergence.renyiDiv (PMF.pure true).toMeasure (PMF.pure false).toMeasure (1 / 2) =
    ⊤ := by
  apply RenyiDivergence.renyiDiv_of_not_ac
  rw [← support_iff_absolutelyContinuous]
  exact not_support_pure
/-! ### Measurable singletons cannot be dropped -/

/-- Under the trivial σ-algebra the point masses at `true` and `false` have the same measure,
so the measure-level divergence is `0` while the finite one is `⊤`. -/
example :
    @RenyiDivergence.renyiDiv Bool ⊥ (@PMF.toMeasure Bool ⊥ (PMF.pure true))
      (@PMF.toMeasure Bool ⊥ (PMF.pure false)) 2 = 0 ∧
    renyiDiv (PMF.pure true) (PMF.pure false) 2 = ⊤ := by
  refine ⟨?_, renyiDiv_of_not_support not_support_pure⟩
  have hmeas : @PMF.toMeasure Bool ⊥ (PMF.pure true) =
      @PMF.toMeasure Bool ⊥ (PMF.pure false) := by
    refine @Measure.ext Bool ⊥ _ _ fun s hs => ?_
    rw [MeasurableSpace.measurableSet_bot_iff] at hs
    rcases hs with rfl | rfl
    · simp only [measure_empty]
    · simp only [measure_univ]
  rw [hmeas]
  exact @RenyiDivergence.renyiDiv_self Bool ⊥ _ _ _ (by norm_num)
/-! ### Orders at most 1: `⊤` on both sides even on support -/

example : RenyiDivergence.renyiDiv P.toMeasure Q.toMeasure (1 / 2) = ⊤ ∧
    renyiDiv P Q (1 / 2) = ⊤ := by
  exact ⟨RenyiDivergence.renyiDiv_of_le_one (by norm_num), renyiDiv_of_le_one (by norm_num)⟩
example : (RenyiDivergence.renyiMoment P.toMeasure Q.toMeasure (1 / 2) : EReal) = ⊤ := by
  rw [coe_renyiMoment_toMeasure, renyiMoment_of_le_one (by norm_num)]
example : RenyiDivergence.renyiDiv P.toMeasure Q.toMeasure 1 = ⊤ := by
  exact RenyiDivergence.renyiDiv_of_le_one le_rfl
/-! ### Rényi DP through the measure-level divergence -/

/-- A constant mechanism is `(2, 0)`-Rényi DP, from the measure-level self-divergence. -/
example : IsRDP (fun _ : Unit => P) (fun _ _ => True) 2 0 := by
  rw [isRDP_iff_renyiDiv_toMeasure_le]
  refine ⟨le_rfl, by norm_num, fun d d' _ => ?_⟩
  show RenyiDivergence.renyiDiv P.toMeasure P.toMeasure 2 ≤ ((0 : ℝ) : EReal)
  rw [RenyiDivergence.renyiDiv_self _ (by norm_num), EReal.coe_zero]
/-- Conversely, Rényi DP bounds the measure-level divergence of the output laws. -/
example (h : IsRDP (fun b : Bool => if b then P else Q) (fun _ _ => True) 2 1) :
    RenyiDivergence.renyiDiv P.toMeasure Q.toMeasure 2 ≤ ((1 : ℝ) : EReal) := by
  rw [isRDP_iff_renyiDiv_toMeasure_le] at h
  have h2 := h.2.2 true false trivial
  simpa using h2
end CSLibExtTest.Privacy.MeasureRenyiDifferentialPrivacyTests
