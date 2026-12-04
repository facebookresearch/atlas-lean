/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the LICENSE file in the root directory
of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQTriangularVirtualLaw
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
open Real Set Filter Topology MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

private noncomputable def triangle : TriParam := ⟨3, 3 / 2, by norm_num, by norm_num⟩

-- Both branches are computed from the same canonical triangular value measure.
example : (triangularVirtualLaw triangle).real (Set.Iic 2) = 2 / 3 := by
  rw [triangularVirtualLaw_real_Iic triangle (by norm_num)]
  norm_num [triangle]

example : (triangularVirtualLaw triangle).real (Set.Iic 3) = 1 := by
  rw [triangularVirtualLaw_real_Iic triangle (by norm_num)]
  norm_num [triangle]

example : HasDerivAt (revenueCurve (triLaw triangle)) 3 (1 / 4) := by
  have h := hasDerivAt_triLaw_revenueCurve triangle (q := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num [triangle])
  rw [ite_eq_left (show (1 / 4 : ℝ) < triangle.r / (triangle.v + triangle.r) by
    norm_num [triangle])] at h
  exact h

example : HasDerivAt (revenueCurve (triLaw triangle)) (-(3 / 2)) (1 / 2) := by
  have h := hasDerivAt_triLaw_revenueCurve triangle (q := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num [triangle])
  rw [ite_eq_right (show ¬ (1 / 2 : ℝ) < triangle.r / (triangle.v + triangle.r) by
    norm_num [triangle])] at h
  exact h

-- The product CDF is the probability of an actual joint box.
example : (Measure.pi (contGridVirtualLaw (by norm_num : (1 : ℝ) ≤ 2) 1)).real
    (Set.univ.pi (fun _ => Set.Iic (3 : ℝ))) = contGridVirtualCDF 2 1 3 :=
  (contGridVirtualCDF_eq_joint (by norm_num) (by norm_num) 1).symm

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.hasDerivAt_triLaw_revenueCurve'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_triLaw_revenueCurve

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.triangularVirtualValue_quantilePrice'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms triangularVirtualValue_quantilePrice

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.triangularVirtualLaw_real_Iic'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms triangularVirtualLaw_real_Iic

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.contGridVirtualCDF_eq_joint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contGridVirtualCDF_eq_joint
