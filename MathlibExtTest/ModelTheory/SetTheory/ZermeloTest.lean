/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.SetTheory.Zermelo

open FirstOrder.Language.SetMembership

/-- The two-element membership relation with `0 ∈ 1` but not `1 ∈ 0`. -/
private def elemRel : Fin 2 → Fin 2 → Prop := fun x y => x < y

example : @memRel (Fin 2) (membershipStructure elemRel) 0 1 := by
  rw [memRel_membershipStructure]
  show (0 : Fin 2) < 1
  decide

example : ¬ @memRel (Fin 2) (membershipStructure elemRel) 1 0 := by
  rw [memRel_membershipStructure]
  show ¬ (1 : Fin 2) < 0
  decide

example : ¬ @memRel (Fin 2) (membershipStructure elemRel) 0 0 := by
  rw [memRel_membershipStructure]
  show ¬ (0 : Fin 2) < 0
  decide

example (φ : MembershipFormula (Fin 1 ⊕ Unit)) :
    separationSentence 1 φ ∈ zermeloTheory := by
  exact Set.mem_union_left _ (Set.mem_union_right _ ⟨1, φ, rfl⟩)

example (φ : MembershipFormula (Fin 1 ⊕ Unit)) :
    inductionSentence 1 φ ∈ zermeloTheory := by
  exact Set.mem_union_right _ ⟨1, φ, rfl⟩

example (φ : MembershipFormula (Fin 1 ⊕ Fin 2)) :
    replacementSentence 1 φ ∈ replacementTheory := by
  exact ⟨1, φ, rfl⟩

example (φ : MembershipFormula (Fin 1 ⊕ Unit)) :
    separationSentence 1 φ ∈ zfTheory := by
  exact Set.mem_union_left _
    (Set.mem_union_left _ (Set.mem_union_right _ ⟨1, φ, rfl⟩))
