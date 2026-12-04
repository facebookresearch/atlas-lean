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

-- A nontrivial cell increment is sandwiched by the distinct endpoint multipliers.
example : 2 * (Q 2 - Q 3) ≤ R 2 - R 3 ∧ R 2 - R 3 ≤ 3 * (Q 2 - Q 3) :=
  Q_sub_le_R_sub_le (by norm_num) (by norm_num)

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
