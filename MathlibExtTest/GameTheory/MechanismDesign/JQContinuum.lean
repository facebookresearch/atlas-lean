/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQContinuum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
open Real Set Filter Topology MeasureTheory

example : continuumVirtualCDF 2 (3 / 2) = Real.exp (-Q 2) := by
  rw [continuumVirtualCDF_eq (by norm_num) (by norm_num), max_eq_right (by norm_num)]

example : continuumObjective 1 = cStar :=
  (continuumObjective_eq_contValue le_rfl).trans contValue_one

example : Tendsto (contGridObjective 1) atTop (𝓝 cStar) := by
  rw [← contValue_one]
  exact tendsto_contGridObjective le_rfl

example : continuumObjective 2 < continuumObjective 1 :=
  strictAntiOn_continuumObjective (by norm_num : (1 : ℝ) ∈ Set.Ici 1)
    (by norm_num : (2 : ℝ) ∈ Set.Ici 1) (by norm_num)

-- The large-price pointwise CDF is unchanged even though the total objective drops strictly.
example : continuumVirtualCDF 2 3 = continuumVirtualCDF 1 3 := by
  rw [continuumVirtualCDF_eq (by norm_num : (1 : ℝ) ≤ 2) (by norm_num),
    continuumVirtualCDF_eq (by norm_num : (1 : ℝ) ≤ 1) (by norm_num)]
  norm_num

-- The weak version on `[1, ∞)` follows from the strict one.
example : continuumObjective 2 ≤ continuumObjective 1 :=
  strictAntiOn_continuumObjective.antitoneOn (by norm_num : (1 : ℝ) ∈ Set.Ici 1)
    (by norm_num : (2 : ℝ) ∈ Set.Ici 1) (by norm_num)

/-! ### A finite grid: `γ = 2`, `n = 0` -/

-- One buyer, at price `3` with increment `R 3`.
example : contGridLast 0 = 0 ∧ contGridPrice 2 0 0 = 3 ∧ contGridIncrement 2 0 0 = R 3 := by
  refine ⟨rfl, by norm_num [contGridPrice], ?_⟩
  simp [contGridIncrement, contGridPrice, contGridLast]
  norm_num

-- Above the price `3` no buyer is active: the product is `1` and the integrand `0`.
example : contGridVirtualCDF 2 0 4 = 1 ∧ contGridIntegrand 2 0 4 = 0 := by
  have h : contGridActive 2 0 4 = ∅ := by
    simp [contGridActive, contGridLast, contGridPrice]
    norm_num
  have h1 : contGridVirtualCDF 2 0 4 = 1 := by simp [contGridVirtualCDF, h]
  exact ⟨h1, by simp [contGridIntegrand, h1]⟩

-- Below it the buyer is active, and the product is `exp (-log (1 + (exp (R 3) - 1) / 3))`.
example : contGridVirtualCDF 2 0 2 = Real.exp (-triangularLogTerm 3 (R 3)) := by
  have h : contGridActive 2 0 2 = {0} := by
    simp [contGridActive, contGridLast, contGridPrice]
  rw [contGridVirtualCDF_eq_exp (by norm_num), contGridLog, h, Finset.sum_singleton]
  congr 3
  · norm_num [contGridPrice]
  · simp [contGridIncrement, contGridPrice, contGridLast]; norm_num

example : IntegrableOn (contGridIntegrand 1 0) (Set.Ioi 1) :=
  integrableOn_contGridIntegrand le_rfl 0

/-! ### Domain-sensitive controls -/

/-- Every finite product with `γ ≥ 1` is at most `1`. -/
theorem contGridVirtualCDF_le_one {γ : ℝ} (hγ : 1 ≤ γ) (n : ℕ) (x : ℝ) :
    contGridVirtualCDF γ n x ≤ 1 := by
  rw [contGridVirtualCDF_eq_exp hγ, Real.exp_le_one_iff, neg_nonpos]
  exact Finset.sum_nonneg fun k _ =>
    (div_nonneg (contGridIncrement_nonneg hγ n k)
      (zero_lt_one.trans (contGridPrice_gt hγ n k)).le).trans
      (div_le_triangularLogTerm (contGridPrice_gt hγ n k).le)

-- `Q 1 = -π²/12`, so the limit formula `exp (-Q (max x γ))` exceeds `1` at `x = γ = 1`.
theorem one_lt_exp_neg_Q_one : 1 < Real.exp (-Q (max 1 1)) := by
  have hQ : Q 1 = -(π ^ 2 / 12) := by
    rw [Q, one_pow, inv_one, sub_self, Real.log_zero, li2PowerSeries_one]
    ring
  rw [max_self, hQ, neg_neg, Real.one_lt_exp_iff]
  positivity

-- So the convergence of the finite products fails at `x = 1`: the hypothesis `1 < x` is needed.
example : ¬ Tendsto (fun n => contGridVirtualCDF 1 n 1) atTop (𝓝 (Real.exp (-Q (max 1 1)))) :=
  fun h => absurd (le_of_tendsto' h fun n => contGridVirtualCDF_le_one le_rfl n 1)
    (not_le.2 one_lt_exp_neg_Q_one)

-- The limit at `γ = 1` is `C* ∈ [5/2, 3)`; in particular the objectives do not tend to `3`.
example : ¬ Tendsto (contGridObjective 1) atTop (𝓝 3) := by
  intro h
  have h1 : Tendsto (contGridObjective 1) atTop (𝓝 cStar) := by
    rw [← contValue_one]; exact tendsto_contGridObjective le_rfl
  exact cStar_lt_three.ne (tendsto_nhds_unique h1 h)

example : 5 / 2 ≤ continuumObjective 1 ∧ continuumObjective 1 < 3 := by
  rw [continuumObjective_eq_contValue le_rfl, contValue_one]
  exact ⟨five_halves_le_cStar, cStar_lt_three⟩

-- Below `1` the closed form is constant, so strictness holds only on `[1, ∞)`.
example : contValue 0 = contValue 1 ∧ ¬ StrictAntiOn contValue (Set.Iic 1) := by
  have h : contValue 0 = contValue 1 := by
    unfold contValue
    refine congrArg (2 + ·) (setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_)
    have hx1 : (1 : ℝ) < x := hx
    simp only [max_eq_left (show (0 : ℝ) ≤ x by linarith), max_eq_left hx1.le]
  refine ⟨h, fun hs => ?_⟩
  have := hs (show (0 : ℝ) ∈ Set.Iic 1 by norm_num) (show (1 : ℝ) ∈ Set.Iic 1 by norm_num)
    zero_lt_one
  exact this.ne h.symm

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.tendsto_contGridVirtualCDF'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_contGridVirtualCDF

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.integrableOn_contGridIntegrand'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integrableOn_contGridIntegrand

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.continuumObjective_eq_contValue'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuumObjective_eq_contValue

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.tendsto_contGridObjective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_contGridObjective

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.strictAntiOn_continuumObjective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms strictAntiOn_continuumObjective
