/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQContinuumGrid
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
open Real Set Filter Topology MeasureTheory

-- Lean index zero is the paper's one-buyer grid, not an empty grid. At the atom, the CDF is one.
example : contGridVirtualCDF 1 0 2 = 1 := by
  have ha : contGridActive 1 0 2 = ∅ := by
    ext k
    have hv : contGridLast 0 = 0 := rfl
    simp only [contGridActive, hv, Finset.mem_filter, Finset.mem_range,
      Finset.notMem_empty, iff_false]
    rintro ⟨hk, hprice⟩
    have hk0 := Nat.lt_one_iff.mp hk
    subst k
    norm_num [contGridPrice] at hprice
  rw [contGridVirtualCDF, ha, Finset.prod_empty]

private lemma exp_R_two : Real.exp (R 2) = 16 / 9 := by
  unfold R
  rw [two_mul, Real.exp_add, Real.exp_log (by norm_num)]
  norm_num

private lemma active_one_zero : contGridActive 1 0 (3 / 2) = {0} := by
  ext k
  have hv : contGridLast 0 = 0 := rfl
  simp only [contGridActive, hv, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · intro h
    exact Nat.lt_one_iff.mp h.1
  · rintro rfl
    norm_num [contGridPrice]

-- Below the atom at 2, the highest-cell increment is R(2) - R(∞) = R(2).
example : contGridVirtualCDF 1 0 (3 / 2) = 18 / 25 := by
  rw [contGridVirtualCDF, active_one_zero, Finset.prod_singleton]
  norm_num [contGridPrice, contGridIncrement, contGridLast, triangularMonopolyQuantile, exp_R_two]

-- The log sum at the same point is `log(1 + (16/9 - 1)/2) = log(25/18)`, matching
-- `18/25 = exp(-log(25/18))`.
example : contGridLog 1 0 (3 / 2) = Real.log (25 / 18) := by
  rw [contGridLog, active_one_zero, Finset.sum_singleton]
  norm_num [contGridPrice, contGridIncrement, contGridLast, triangularLogTerm, exp_R_two]

example : contGridLast 1 + 1 = 4 := by decide

private lemma R_third : R (1 / 3) = -Real.log 2 := by
  have h8 : ((1 / 3 : ℝ) ^ 2 / ((1 / 3) ^ 2 - 1)) = -(2 ^ 3)⁻¹ := by norm_num
  unfold R
  rw [h8, Real.log_neg_eq_log, Real.log_inv, Real.log_pow]
  push_cast
  ring

-- Outside `γ ≥ 1` the product need not be a probability: for `γ = -2/3` and `n = 0` the price is
-- `1/3`, the increment is `R(1/3) = -log 2`, the quantile is `3`, and the product at `0` is `-2`.
example : contGridVirtualCDF (-2 / 3) 0 0 = -2 := by
  have ha : contGridActive (-2 / 3) 0 0 = {0} := by
    ext k
    have hv : contGridLast 0 = 0 := rfl
    simp only [contGridActive, hv, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · intro h
      exact Nat.lt_one_iff.mp h.1
    · rintro rfl
      norm_num [contGridPrice]
  have hp : contGridPrice (-2 / 3) 0 0 = 1 / 3 := by norm_num [contGridPrice]
  have hi : contGridIncrement (-2 / 3) 0 0 = -Real.log 2 := by
    rw [contGridIncrement, hp, R_third]
    simp [contGridLast]
  rw [contGridVirtualCDF, ha, Finset.prod_singleton, hp, hi, triangularMonopolyQuantile,
    Real.exp_neg, Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
  norm_num

-- At mesh size 2 the four grid prices are 5/2, 3, 7/2 and 4; equality at 3 is inactive.
example : contGridActive 2 1 3 = {2, 3} := by
  rw [contGridActive_eq_Ico]
  have hs : contGridStart 2 1 3 = 2 := by norm_num [contGridStart]
  rw [hs]
  decide

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.contGridActive_eq_Ico'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contGridActive_eq_Ico

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.contGridVirtualCDF_eq_exp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contGridVirtualCDF_eq_exp

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.sum_triangularMonopolyQuantile_potential_eq_R'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_triangularMonopolyQuantile_potential_eq_R
