/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQContinuumEstimates
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
open Real Set Filter Topology MeasureTheory

-- At v=1 Jensen's lower bound is exact; at v=2 it still gives a positive lower bound.
example : triangularLogTerm 1 2 = 2 := by
  rw [triangularLogTerm, div_one, add_comm, sub_add_cancel, Real.log_exp]

example : 1 / 2 ≤ triangularLogTerm 2 1 := div_le_triangularLogTerm (by norm_num)

-- The lower bound holds for negative increments too.
example : -1 / 2 ≤ triangularLogTerm 2 (-1) := div_le_triangularLogTerm (by norm_num)

-- The price restriction `v ≥ 1` cannot be dropped: `L(1/2, log 2) = log 3 < log 4`.
example : triangularLogTerm (1 / 2) (Real.log 2) = Real.log 3 ∧
    triangularLogTerm (1 / 2) (Real.log 2) < Real.log 2 / (1 / 2) := by
  have h : triangularLogTerm (1 / 2) (Real.log 2) = Real.log 3 := by
    rw [triangularLogTerm, Real.exp_log (by norm_num)]
    norm_num
  refine ⟨h, ?_⟩
  have h4 : Real.log 2 / (1 / 2) = Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  rw [h, h4]
  exact Real.log_lt_log (by norm_num) (by norm_num)

-- The upper bound at the endpoint `d = 0` is an equality `0 ≤ 0`, at `d = D` it uses the factor
-- `exp d`, and in the interior a larger `D` also works.
example : triangularLogTerm 3 0 ≤ Real.exp 0 * (0 / 3) :=
  triangularLogTerm_le (by norm_num) le_rfl le_rfl

example : triangularLogTerm 2 0 = 0 := by simp [triangularLogTerm]

example : triangularLogTerm 2 1 ≤ Real.exp 1 * (1 / 2) :=
  triangularLogTerm_le (by norm_num) (by norm_num) le_rfl

example : triangularLogTerm 2 1 ≤ Real.exp 2 * (1 / 2) :=
  triangularLogTerm_le (by norm_num) (by norm_num) (by norm_num)

-- A nontrivial cell increment is sandwiched by the distinct endpoint multipliers.
example : 2 * (Q 2 - Q 3) ≤ R 2 - R 3 ∧ R 2 - R 3 ≤ 3 * (Q 2 - Q 3) :=
  Q_sub_le_R_sub_le (by norm_num) (by norm_num)

-- A cell near the singular price `1`, and a degenerate cell `a = b`.
example : 3 / 2 * (Q (3 / 2) - Q 2) ≤ R (3 / 2) - R 2 ∧ R (3 / 2) - R 2 ≤ 2 * (Q (3 / 2) - Q 2) :=
  Q_sub_le_R_sub_le (by norm_num) (by norm_num)

example : 2 * (Q 2 - Q 2) ≤ R 2 - R 2 ∧ R 2 - R 2 ≤ 2 * (Q 2 - Q 2) :=
  Q_sub_le_R_sub_le (by norm_num) le_rfl

-- The finite-difference bound for `R`: with `a = v = 2` and `w = 3` the constant is `2/3`; an
-- interior `v` and the endpoint `v = w` are also covered.
example : R 2 - R 3 ≤ 2 / ((2 : ℝ) ^ 2 - 1) * (3 - 2) :=
  R_sub_le_of_ge (by norm_num) le_rfl (by norm_num)

example : R (5 / 2) - R 3 ≤ 2 / ((2 : ℝ) ^ 2 - 1) * (3 - 5 / 2) :=
  R_sub_le_of_ge (by norm_num) (by norm_num) (by norm_num)

example : R 3 - R 3 ≤ 2 / ((2 : ℝ) ^ 2 - 1) * (3 - 3) :=
  R_sub_le_of_ge (by norm_num) (by norm_num) le_rfl

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.div_le_triangularLogTerm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms div_le_triangularLogTerm

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.triangularLogTerm_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms triangularLogTerm_le

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.Q_sub_le_R_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Q_sub_le_R_sub_le

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.R_sub_le_of_ge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms R_sub_le_of_ge
