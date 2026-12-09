/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.VarietyIdentitiesSharedDefs

namespace MathlibExt.Algebra.VarietyIdentitiesShared

/-- The empty word is a law of every group. -/
example (G : Type) [Group G] : IsGroupLaw G 1 := fun g => by simp

/-- The single variable `x₀` is not a law of a nontrivial group. -/
example : ¬ IsGroupLaw (Multiplicative (ZMod 2)) (FreeGroup.of 0) := fun h => by
  have := h fun _ => Multiplicative.ofAdd 1
  simp at this
  exact absurd this (by decide)

/-- Every group lies in the variety defined by no laws. -/
example (G : Type) [Group G] : InVariety ∅ G := by
  simp [InVariety]

/-- The laws of the trivial group are finitely based: the single law `x₀` implies every law. -/
example : GroupLawsFinitelyBased Unit :=
  ⟨{FreeGroup.of 0}, fun _ _ _ => Subsingleton.elim _ _, fun H _ hB w _ g => by
    simpa using hB _ (Finset.mem_singleton_self _) fun _ => FreeGroup.lift g w⟩

/-- The zero polynomial is an identity of every ring. -/
example (A : Type) [NonUnitalRing A] : IsRingIdentity A 0 := fun a => by simp

/-- The zero element of the free Lie ring is an identity of every Lie ring. -/
example (L : Type) [LieRing L] : IsLieIdentity L 0 := fun a => by simp

end MathlibExt.Algebra.VarietyIdentitiesShared
