/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Sites.CoverageComparison
import MathlibExt.CategoryTheory.Sites.PresieveTransport

/-!
Consumer checks for cover generators and image descent. The walking-cospan example checks
that image descent does not supply the converse when a functor identifies independent legs.
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe v₁ v₂ u₁ u₂ w

namespace CoverageComparisonTests

section Generators

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D)

private def noGenerators : Coverage D where
  coverings _ := ∅
  pullback := by
    intro X Y f R hR
    exact hR.elim

-- A target coverage with no generators imposes no extra cover-lifting hypothesis.
example (J : GrothendieckTopology C) :
    F.IsCocontinuous J (noGenerators (D := D)).toGrothendieck := by
  apply F.isCocontinuous_of_coverage
  intro X R hR
  exact hR.elim

-- The source topology need not be given by a chosen coverage.
example (J : GrothendieckTopology C) (K : Coverage D)
    (h : ∀ X R, R ∈ K (F.obj X) → (Sieve.generate R).functorPullback F ∈ J X) :
    F.IsCocontinuous J K.toGrothendieck :=
  (F.isCocontinuous_iff_of_coverage J K).2 h

-- A monotone change of topology preserves covers; only the source is presented by generators.
example {J K : GrothendieckTopology C} (h : J ≤ K) :
    CoverPreserving J.toCoverage.toGrothendieck K (𝟭 C) := by
  apply (𝟭 C).coverPreserving_of_coverage
  intro X R hR
  simpa only [Functor.id_obj, Presieve.map_id] using h X hR

-- The lifting criterion accepts refinement after generating sieves.
example (J : Coverage C) (K : Coverage D)
    (h : ∀ X R, R ∈ K (F.obj X) →
      ∃ S : Presieve X, S ∈ J X ∧ S.map F ≤ Sieve.generate R) :
    F.IsCocontinuous J.toGrothendieck K.toGrothendieck :=
  F.isCocontinuous_of_coverages J K h

-- Generator-based preservation composes through the existing Mathlib API.
example (J K L : Coverage C)
    (hJK : ∀ X R, R ∈ J X → Sieve.generate R ∈ K.toGrothendieck X)
    (hKL : ∀ X R, R ∈ K X → Sieve.generate R ∈ L.toGrothendieck X) :
    CoverPreserving J.toGrothendieck L.toGrothendieck ((𝟭 C) ⋙ (𝟭 C)) := by
  have h₁ : CoverPreserving J.toGrothendieck K.toGrothendieck (𝟭 C) := by
    apply (𝟭 C).coverPreserving_of_coverage
    intro X R hR
    simpa only [Functor.id_obj, Presieve.map_id] using hJK X R hR
  have h₂ : CoverPreserving K.toGrothendieck L.toGrothendieck (𝟭 C) := by
    apply (𝟭 C).coverPreserving_of_coverage
    intro X R hR
    simpa only [Functor.id_obj, Presieve.map_id] using hKL X R hR
  exact CoverPreserving.comp J.toGrothendieck K.toGrothendieck h₁ h₂

-- The generator-preservation equivalence is used in both directions with arbitrary K.
example (J : Coverage C) (K : GrothendieckTopology D)
    (h : CoverPreserving J.toGrothendieck K F) :
    ∀ X R, R ∈ J X → Sieve.generate (R.map F) ∈ K (F.obj X) :=
  (F.coverPreserving_iff_of_coverage J K).1 h

example (J : Coverage C) (K : GrothendieckTopology D)
    (h : ∀ X R, R ∈ J X → Sieve.generate (R.map F) ∈ K (F.obj X)) :
    CoverPreserving J.toGrothendieck K F :=
  (F.coverPreserving_iff_of_coverage J K).2 h

-- Empty families are included, with independent source, target, and value universes.
example (X : C) {P : Dᵒᵖ ⥤ Type w}
    (h : (⊥ : Presieve X).IsSheafFor (F.op ⋙ P)) :
    (⊥ : Presieve (F.obj X)).IsSheafFor P := by
  simpa only [Presieve.map_bot] using h.map_of_comp F

end Generators

namespace OneWay

private def legObj : Bool → WalkingCospan
  | false => WalkingCospan.left
  | true => WalkingCospan.right

private def leg : ∀ i, legObj i ⟶ WalkingCospan.one
  | false => WalkingCospan.Hom.inl
  | true => WalkingCospan.Hom.inr

private def legs : Presieve WalkingCospan.one := Presieve.ofArrows legObj leg

private def point : Discrete PUnit := Discrete.mk PUnit.unit

private def collapse : WalkingCospan ⥤ Discrete PUnit :=
  (Functor.const WalkingCospan).obj point

private def twoValues : (Discrete PUnit)ᵒᵖ ⥤ Type :=
  (Functor.const _).obj Bool

private def disagreeing : legs.FamilyOfElements (collapse.op ⋙ twoValues) :=
  fun Y _ _ ↦ match Y with
    | WalkingCospan.left => false
    | WalkingCospan.right => true
    | WalkingCospan.one => false

private theorem disagreeing_compatible : disagreeing.Compatible := by
  intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
  rcases hf₁ with ⟨i⟩
  rcases hf₂ with ⟨j⟩
  cases i <;> cases j <;> cases g₁ <;> cases g₂ <;> rfl

-- The two legs have no common source in this category, so their unequal constant values
-- form a compatible family with no amalgamation.
example : ¬ legs.IsSheafFor (collapse.op ⋙ twoValues) := by
  intro h
  obtain ⟨b, hb, _⟩ := h disagreeing disagreeing_compatible
  have hfalse : b = false := hb WalkingCospan.Hom.inl ⟨false⟩
  have htrue : b = true := hb WalkingCospan.Hom.inr ⟨true⟩
  cases hfalse.symm.trans htrue

private theorem map_legs_eq_top : legs.map collapse = ⊤ := by
  apply le_antisymm le_top
  intro Y f hf
  have hY : Y = point := Discrete.ext (Subsingleton.elim _ _)
  subst Y
  have hf' : f = collapse.map WalkingCospan.Hom.inl := Subsingleton.elim _ _
  rw [hf']
  exact .of ⟨false⟩

-- In the target both legs become the identity. The image family satisfies descent even
-- though the original family does not, making the one-way scope observable.
example : (legs.map collapse).IsSheafFor twoValues := by
  rw [map_legs_eq_top]
  exact Presieve.isSheafFor_top _

end OneWay

end CoverageComparisonTests
