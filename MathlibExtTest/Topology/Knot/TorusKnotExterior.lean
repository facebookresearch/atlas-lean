/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Knot.TorusKnotExterior
import Mathlib.Tactic

open TorusKnot Set
open scoped unitInterval
namespace TrefoilSpineTest

-- In the trefoil spine a half turn agrees on the degree-two end, but not on the
-- degree-three end, nor on an interior circle. The seam winds twice and three times.
example (c : Nat.Coprime 2 3) :
    let u : UnitAddCircle := ((1/2:ℝ) : UnitAddCircle)
    ribbon c (0, u) = ribbon c (0, 0) ∧ ribbon c (1, u) ≠ ribbon c (1, 0) ∧
    ribbon c (⟨1/2, by norm_num⟩, u) ≠ ribbon c (⟨1/2, by norm_num⟩, 0) ∧
    coreClass c false ^ 2 = coreClass c true ^ 3 := by
  intro u; have even : 2 • u = 0 := by
    change 2 • ((1/2:ℝ) : UnitAddCircle) = 0; rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    norm_num [AddCircle.coe_period]
  have ne : u ≠ 0 := fun h ↦ (by norm_num : (1/2:ℝ) ≠ 0)
    ((AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1:ℝ)) (by norm_num)).mp h)
  have odd : 3 • u ≠ 0 := by rwa [show 3 = 2+1 by rfl, succ_nsmul, even, zero_add]
  have E := (ribbon_model c).2
  refine ⟨(E ..).mpr ⟨rfl, Or.inr (by simpa using even), Or.inl rfl⟩, ?_, ?_,
    (seam_powers c).1.symm.trans (seam_powers c).2⟩
  · intro h; have e := ((E ..).mp h).2.2.resolve_left one_ne_zero; exact odd (by simpa using e)
  · intro h
    have hn : (⟨1/2, by norm_num⟩ : I) ≠ 0 := fun z ↦
      (by norm_num : (1/2:ℝ) ≠ 0) (congrArg Subtype.val z)
    exact odd (by simpa using ((E ..).mp h).2.2.resolve_left hn)

end TrefoilSpineTest
