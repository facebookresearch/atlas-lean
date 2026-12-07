/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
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

-- Control for the quantile hypothesis `q ≤ 1 - F p`: with `v = 2`, `q = 1/2`, `p = 1` and
-- `F 1 = 3/4`, the curve `r(1/4) = 1/4`, `r(z) = 2(1 - z)` on `[1/2, 1]` satisfies the other
-- hypotheses, but `1 - F 1 = 1/4 < 1/2` and the potential is `log(4/3)`, not `log 3`.
example : pricingPotential (fun _ => 3 / 4) 1 = Real.log (4 / 3) ∧
    Real.log (4 / 3) ≠ Real.log (1 + 2 * (1 / 2) / (1 - 1 / 2)) := by
  constructor
  · norm_num [pricingPotential]
  · rw [show (1 : ℝ) + 2 * (1 / 2) / (1 - 1 / 2) = 3 by norm_num]
    exact (Real.log_lt_log (by norm_num) (by norm_num)).ne

-- Control for `q < 1`: on `[1, 2]`, `F p = p - 1` and `r(z) = (2 - z) z` with `v = q = 1` satisfy
-- every other hypothesis, but `F 1 = 0`, so the potential is `0` at `1` and `log(5/2) > 0` at
-- `3/2`: it is not strictly decreasing.
example : ¬ StrictAntiOn (pricingPotential (fun p => p - 1)) (Set.Icc (1 : ℝ) 2) := by
  intro h
  have h1 : pricingPotential (fun p => p - 1) 1 = 0 := by norm_num [pricingPotential]
  have h32 : pricingPotential (fun p => p - 1) (3 / 2) = Real.log (5 / 2) := by
    norm_num [pricingPotential]
  have hlt := h (⟨le_rfl, by norm_num⟩ : (1 : ℝ) ∈ Set.Icc 1 2)
    (⟨by norm_num, by norm_num⟩ : (3 / 2 : ℝ) ∈ Set.Icc 1 2) (by norm_num)
  rw [h1, h32] at hlt
  linarith [Real.log_pos (show (1 : ℝ) < 5 / 2 by norm_num)]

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
