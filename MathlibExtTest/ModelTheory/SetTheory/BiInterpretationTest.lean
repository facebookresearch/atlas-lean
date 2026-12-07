/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.SetTheory.BiInterpretation

open FirstOrder.Language.SetMembership

/-- The two-element membership relation with `0 ∈ 1` but not `1 ∈ 0`. -/
private def elemRel : Fin 2 → Fin 2 → Prop := fun x y => x < y

/-- The two-element membership structure. -/
private def twoElem : MembershipStructure.{0} := ⟨Fin 2, membershipStructure elemRel⟩

/-- The domain of the unary identity coding: every one-tuple is admissible. -/
private def identityDomain : (Fin 1 → Fin 2) → Prop := fun _ => True

/-- The unary identity coding on the two-element structure. -/
private def identityCoding : ModelCoding twoElem twoElem where
  arity := 1
  domain := identityDomain
  decode := fun x => x.val 0

/-- Decoding preserves equality of entries in the two positions. -/
example (x : Fin 2 × Fin 1 → Fin 2) :
    identityCoding.Equality x ↔ x (0, 0) = x (1, 0) := by
  constructor
  · intro h
    exact h.2.2
  · intro h
    exact ⟨trivial, trivial, h⟩

/-- Decoding preserves membership in the right direction. -/
example (x : Fin 2 × Fin 1 → Fin 2) :
    identityCoding.Membership x ↔ elemRel (x (0, 0)) (x (1, 0)) := by
  constructor
  · intro h
    exact h.2.2
  · intro h
    exact ⟨trivial, trivial, h⟩

/-- The round trip returns the input when the representative decodes to it. -/
example (x : Unit ⊕ (Fin 1 × Fin 1) → Fin 2)
    (h : x (Sum.inr (0, 0)) = x (Sum.inl ())) :
    identityCoding.RoundTrip identityCoding x := by
  exact ⟨fun _ => trivial, trivial, h⟩

/-- The constant coding with the same domain. -/
private def constCoding : ModelCoding twoElem twoElem where
  arity := 1
  domain := identityDomain
  decode := fun _ => (0 : Fin 2)

/-- The constant decoder misses the target element `1`, so it is not an interpretation. -/
example : ¬ constCoding.IsInterpretation := by
  intro h
  obtain ⟨x, hx⟩ := h.1 (1 : Fin 2)
  have h0 : constCoding.decode x = (0 : Fin 2) := rfl
  rw [h0] at hx
  exact (by decide : (0 : Fin 2) ≠ 1) hx
