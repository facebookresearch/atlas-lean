/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CATZeroGroup

namespace MathlibExt.GroupTheory

open MathlibExt.Geometry.CATZeroSpaceShared

/-- `IsCocompactSMul` unfolds to the existence of a compact set whose translates cover the space. -/
example (G X : Type*) [TopologicalSpace X] [SMul G X] :
    IsCocompactSMul G X ↔
      ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, x ∈ (fun y ↦ g • y) '' K := by
  rfl

/-- Every finite group is a CAT(0) group, witnessed by its trivial action on a one-point space. -/
example (G : Type) [Group G] [Finite G] : IsCATZeroGroup G := by
  let _ : MulAction G PUnit := {
    smul := fun _ _ ↦ default
    one_smul := fun _ ↦ rfl
    mul_smul := fun _ _ _ ↦ rfl }
  let _ : IsIsometricSMul G PUnit := ⟨fun _ _ _ ↦ rfl⟩
  refine ⟨PUnit, inferInstance, inferInstance, inferInstance, ?_, inferInstance, inferInstance, ?_⟩
  · refine ⟨inferInstance, ?_, IsCAT0FourPoint.of_subsingleton PUnit⟩
    intro x y
    refine ⟨fun _ ↦ default, ?_⟩
    simp
  · refine ⟨Set.univ, isCompact_univ, ?_⟩
    intro x
    refine ⟨1, ?_⟩
    exact ⟨default, Set.mem_univ _, Subsingleton.elim _ _⟩

end MathlibExt.GroupTheory
