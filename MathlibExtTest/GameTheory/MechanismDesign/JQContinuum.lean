/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQContinuum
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

example : continuumObjective 2 ≤ continuumObjective 1 :=
  antitoneOn_continuumObjective (by norm_num : (1 : ℝ) ∈ Set.Ici 1)
    (by norm_num : (2 : ℝ) ∈ Set.Ici 1) (by norm_num)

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
