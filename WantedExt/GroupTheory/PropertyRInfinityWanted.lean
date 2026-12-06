/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Finite.Defs
public import MathlibExt.GroupTheory.TrivialCentreTwistedClassKourovka18Problem15

/-! # Property R∞ and invariance under inner composition -/

@[expose] public section

namespace MathlibExt.GroupTheory.PropertyRInfinityWanted

open TrivialCentreTwistedClassKourovka18Problem15Wanted (twistedUnitClass)

/-- The relation `x ∼φ y` holds when `φ w * x * w⁻¹ = y` for some `w`. -/
def twistedConjugacySetoid {G : Type*} [Group G] (φ : G ≃* G) : Setoid G where
  r x y := ∃ w : G, φ w * x * w⁻¹ = y
  iseqv := by
    constructor
    · intro x
      exact ⟨1, by simp⟩
    · rintro x _ ⟨w, rfl⟩
      exact ⟨w⁻¹, by simp [mul_assoc]⟩
    · rintro x _ _ ⟨w, rfl⟩ ⟨v, rfl⟩
      exact ⟨v * w, by simp [mul_assoc]⟩

/-- In the Kourovka side convention, the identity class contains `y` precisely when
`y⁻¹ ∈ twistedUnitClass φ`. -/
theorem twistedConjugacy_one_iff {G : Type*} [Group G] (φ : G ≃* G) (y : G) :
    (twistedConjugacySetoid φ).r 1 y ↔ y⁻¹ ∈ twistedUnitClass φ := by
  change (∃ w : G, φ w * 1 * w⁻¹ = y) ↔ ∃ g : G, g⁻¹ * φ g = y⁻¹
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w⁻¹, by simp⟩
  · rintro ⟨g, hg⟩
    refine ⟨g⁻¹, ?_⟩
    simpa using congrArg Inv.inv hg

/-- `R∞(φ)` means that the quotient by `φ`-twisted conjugacy is infinite. -/
def HasRInfinityFor {G : Type*} [Group G] (φ : G ≃* G) : Prop :=
  Infinite (Quotient (twistedConjugacySetoid φ))

/-- A group has property `R∞` if it has infinitely many twisted conjugacy classes for
every automorphism. -/
def HasRInfinity (G : Type*) [Group G] : Prop :=
  ∀ φ : G ≃* G, HasRInfinityFor φ

/-- **Property R∞ and inner composition.** For a group `G`, property `R∞` means that for
every automorphism `φ` the classes of `x ∼φ y ↔ ∃ w, φ w * x * w⁻¹ = y` form an infinite
quotient. For a fixed `φ`, this condition is `R∞(φ)`. Precomposing or postcomposing `φ` with
the inner automorphism `x ↦ a * x * a⁻¹` preserves `R∞(φ)`.

Source: Francesco Fournier-Facio, Harry Iveson, Armando Martino, Wagner Sgobbi and Peter Wong,
"Property R∞ for groups with infinitely many ends", Geometriae Dedicata 220(3):25 (2026),
doi:10.1007/s10711-026-01078-x; arXiv:2504.12002v3, Definitions 2.1.1, 2.1.3 and 2.1.5,
Lemmas 2.1.2 and 2.1.4. -/
public theorem_wanted rInfinity_innerComposition_iff {G : Type*} [Group G]
    (φ : G ≃* G) (a : G) :
    (HasRInfinityFor (φ.trans (MulAut.conj a)) ↔ HasRInfinityFor φ) ∧
      (HasRInfinityFor ((MulAut.conj a).trans φ) ↔ HasRInfinityFor φ)

end MathlibExt.GroupTheory.PropertyRInfinityWanted
