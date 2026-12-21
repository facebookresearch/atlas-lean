/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.CylinderTwist
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic

/-! # A boundary-fixed cylinder map with a plateau in its height -/

open CylinderTwist Set ContinuousMap
local notation "T" => UnitAddCircle
local notation "I" => unitInterval
noncomputable section
namespace CylinderTwistTest
private def d : C(Cylinder, ℝ) := ⟨fun z ↦ 2 * z.2.val + z.2.val * (1 - z.2.val), by fun_prop⟩
private def ht : C(I, I) := ⟨fun t ↦ projIcc 0 1 zero_le_one (2 * t.val),
  continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)⟩
private def skew : Fixed := ⟨⟨fun z ↦ (z.1 + (d z : T), ht z.2), by
  apply Continuous.prodMk _ (ht.continuous.comp continuous_snd)
  exact continuous_fst.add ((AddCircle.continuous_mk' _).comp d.continuous)⟩, by
  rintro ⟨x, s⟩ (h | h) <;> change s = _ at h <;> subst s
  · apply Prod.ext <;> norm_num [d, ht, projIcc]
  · apply Prod.ext
    · change x + (d (x, 1) : T) = x
      have h : d (x, 1) = (2 : ℝ) := by norm_num [d]
      rw [h, show ((2 : ℝ) : T) = 0 from (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr
        ⟨(2 : ℤ), by norm_num⟩, add_zero]
    · apply Subtype.ext; norm_num [ht, projIcc]⟩
private lemma liftD (z : Cylinder) : displacement (skew, z) = d z := by
  apply displacement_of_lift skew d _ (by norm_num [d]); intro w
  change (d w : T) = w.1 + (d w : T) - w.1; abel
private lemma two : index skew = 2 := by
  have h := (displacement_top skew 0).symm.trans (liftD (0, 1)); norm_num [d] at h; exact_mod_cast h
private def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

-- At the middle of the input cylinder, skew is already at the very top.
-- The outer shear must therefore contribute -3, not -3/2, to this real lift.
example : let f := compose (shear (-3)) skew
    displacement (f, (0, half)) = -(7 / 4 : ℝ) ∧ index f = -1 ∧
    f.val.HomotopicRel (shear (-1)).val rim ∧ ¬f.val.HomotopicRel (shear 0).val rim := by
  intro f
  have hi : index f = -1 := by
    change index (compose _ _) = _; rw [(composition ..).2, index_shear, two]; norm_num
  refine ⟨?_, hi, (relative_iff ..).mpr (hi.trans (index_shear _).symm), ?_⟩
  · change displacement (compose _ _, _) = _
    rw [(composition ..).1, displacement_shear, liftD]; norm_num [half, skew, d, ht, projIcc]
  · rw [relative_iff, hi, index_shear]; norm_num

end CylinderTwistTest
