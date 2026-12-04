/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the LICENSE file in the root directory
of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQPotential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
open Real Set Filter Topology

private noncomputable def lowerCDF (p : ℝ) : ℝ := p / (p + 2)

private lemma lowerCDF_potential {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) :
    pricingPotential lowerCDF p = Real.log 3 := by
  have hden : 0 < p + 2 := by linarith
  have hq : lowerCDF p ≤ 1 / 2 := by
    unfold lowerCDF
    apply (div_le_iff₀ hden).2
    linarith
  calc
    _ = Real.log (1 + 2 * (1 / 2) / (1 - 1 / 2)) := by
      apply pricingPotential_eq_of_affine_segment (r := fun z => 2 * (1 - z))
      · exact div_pos hp hden
      · linarith
      · unfold lowerCDF
        field_simp
        ring
      · intro z _
        norm_num
    _ = _ := by norm_num

-- Distinct interior prices in the normalized affine branch have identical potentials.
example : pricingPotential lowerCDF 1 = pricingPotential lowerCDF (1 / 2) := by
  rw [lowerCDF_potential (by norm_num) (by norm_num),
    lowerCDF_potential (by norm_num) (by norm_num)]

-- A genuine non-singleton decreasing segment, from the curve r(z)=(2-z)z below its peak.
example : StrictAntiOn (pricingPotential (fun p => p - 1)) (Set.Icc (3 / 2 : ℝ) 2) := by
  apply strictAntiOn_pricingPotential_of_monotone_segment (r := fun z => (2 - z) * z)
    (v := 3 / 2) (q := 1 / 2) (by norm_num) (by norm_num)
  · exact fun _ hp => hp.1
  · intro p _ t _ h
    dsimp
    linarith
  · intro p hp
    exact ⟨by linarith [hp.2], by linarith [hp.1]⟩
  · intro p _
    ring
  · intro p hp t ht h
    dsimp
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2 - p - t by linarith [hp.2, ht.2])]

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.pricingPotential_eq_of_affine_segment'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pricingPotential_eq_of_affine_segment

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.strictAntiOn_pricingPotential_of_monotone_segment'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms strictAntiOn_pricingPotential_of_monotone_segment
