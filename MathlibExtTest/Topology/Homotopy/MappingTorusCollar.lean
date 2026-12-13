/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.MappingTorusCollar
import Mathlib.Tactic

noncomputable section
open MappingTorusPresentation FundamentalGroup Set Function
open scoped unitInterval
open MappingTorusPresentation.Collar
variable {X : Type*} [TopologicalSpace X] (f : C(X, X))

example (x : X) : fiber f x ∈ seamSet f ∧ fiber f x ∉ middleSet f := by
  have notIn : fiber f x ∉ middleSet f := by
    rw [fiber_apply, pre_middle]; exact fun h ↦ h.2 rfl
  have h : fiber f x ∈ seamSet f ∪ middleSet f := (opens f).2.2 ▸ mem_univ _
  exact ⟨h.resolve_right notIn, notIn⟩

example (z : middleSet f) : ∃! p : ↥(cylinder f ⁻¹' middleSet f), cylinder f p.val = z.val := by
  refine ⟨(middleHomeo f).symm z, (middleHomeo_apply ..).symm.trans ?_, ?_⟩
  · exact congrArg Subtype.val ((middleHomeo f).apply_symm_apply z)
  · intro p e; apply (middleHomeo f).injective
    exact (Subtype.ext ((middleHomeo_apply f p).trans e)).trans
      ((middleHomeo f).apply_symm_apply z).symm

end
