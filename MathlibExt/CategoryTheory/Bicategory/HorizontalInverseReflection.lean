/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.EpiMono

/-!
# Horizontal inverse reflection in a bicategory

The inverse/interchange argument used in JFS Lemma 2.8 is an argument in the
ordinary hom categories of a bicategory. An invertible horizontal composite
gives one split inverse of a whiskered 2-morphism. The opposite horizontal
composite gives the other split inverse. Whiskering by an equivalence is fully
faithful, so these split inverses reflect to the original 2-morphism.

The endpoint hypotheses below are bicategorical equivalences, with unit and
counit 2-isomorphisms. They are not strict inverse equations for 1-morphisms.
-/

@[expose] public section

universe w v u v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Bicategory.HorizontalInverseReflection

section Categories

variable {C : Type u₁} [Category.{v₁} C]
  {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]
  {X Y : C}

/-- Reflect the left factor of an invertible composite to a split monomorphism. -/
noncomputable def reflectedSplitMono (F : C ⥤ D) (hF : F.FullyFaithful)
    (α : X ⟶ Y) {Z : D} (r : F.obj Y ⟶ Z) [IsIso (F.map α ≫ r)] :
    SplitMono α where
  retraction := hF.preimage (r ≫ inv (F.map α ≫ r))
  id := hF.map_injective (by simp [← Category.assoc])

/-- Reflect the right factor of an invertible composite to a split epimorphism. -/
noncomputable def reflectedSplitEpi (F : C ⥤ E) (hF : F.FullyFaithful)
    (α : X ⟶ Y) {Z : E} (s : Z ⟶ F.obj X) [IsIso (s ≫ F.map α)] :
    SplitEpi α where
  section_ := hF.preimage (inv (s ≫ F.map α) ≫ s)
  id := hF.map_injective (by simp [Category.assoc])

/-- Two opposite invertible composites, detected by fully faithful functors,
give a genuine inverse of the original arrow. -/
theorem isIso_of_two_composites (F : C ⥤ D) (hF : F.FullyFaithful)
    (G : C ⥤ E) (hG : G.FullyFaithful) (α : X ⟶ Y)
    {Z : D} (r : F.obj Y ⟶ Z) {T : E} (s : T ⟶ G.obj X)
    (hr : IsIso (F.map α ≫ r)) (hs : IsIso (s ≫ G.map α)) : IsIso α := by
  let _ := hr
  let _ := hs
  let _ : IsSplitMono α := IsSplitMono.mk' (reflectedSplitMono F hF α r)
  let _ : IsSplitEpi α := IsSplitEpi.mk' (reflectedSplitEpi G hG α s)
  exact isIso_of_mono_of_isSplitEpi α

end Categories

section Bicategories

variable {B : Type u} [Bicategory.{w, v} B] {a b c d : B}

open Bicategory

/-- Postcomposition by a bicategorical equivalence is an equivalence of hom
categories. The unit and counit are assembled from the native associators and
the given unit and counit 2-isomorphisms. -/
def postcompEquivalence (a : B) (e : Bicategory.Equivalence b c) :
    CategoryTheory.Equivalence (a ⟶ b) (a ⟶ c) :=
  CategoryTheory.Equivalence.mk (postcomp a e.hom) (postcomp a e.inv)
    ((rightUnitorNatIso a b).symm ≪≫
      (postcomposing a b b).mapIso e.unit ≪≫
      (associatorNatIsoLeft a e.hom e.inv).symm)
    (associatorNatIsoLeft a e.inv e.hom ≪≫
      (postcomposing a c c).mapIso e.counit ≪≫ rightUnitorNatIso a c)

/-- Precomposition by a bicategorical equivalence is an equivalence of hom
categories. -/
def precompEquivalence (e : Bicategory.Equivalence a b) (c : B) :
    CategoryTheory.Equivalence (b ⟶ c) (a ⟶ c) :=
  CategoryTheory.Equivalence.mk (precomp c e.hom) (precomp c e.inv)
    ((leftUnitorNatIso b c).symm ≪≫
      (precomposing b b c).mapIso e.counit.symm ≪≫
      associatorNatIsoRight e.inv e.hom c)
    ((associatorNatIsoRight e.hom e.inv c).symm ≪≫
      (precomposing a a c).mapIso e.unit.symm ≪≫ leftUnitorNatIso a c)

/-- The concrete inverse/interchange primitive: one horizontal composite
splits `α` on the left, the other on the right. No homotopy bicategory or final
invertibility outcome is supplied as a premise. -/
theorem isIso_of_whiskered_composites {f g : a ⟶ b} (α : f ⟶ g)
    (right : Bicategory.Equivalence b c) (left : Bicategory.Equivalence d a)
    {s : b ⟶ c} (β : right.hom ⟶ s) {p : d ⟶ a} (γ : p ⟶ left.hom)
    [IsIso ((α ▷ right.hom) ≫ (g ◁ β))]
    [IsIso ((γ ▷ f) ≫ (left.hom ◁ α))] : IsIso α := by
  have hr : IsIso ((postcomp a right.hom).map α ≫ (g ◁ β)) := by
    dsimp only [postcomp]
    exact inferInstance
  have hs : IsIso ((γ ▷ f) ≫ (precomp b left.hom).map α) := by
    dsimp only [precomp]
    exact inferInstance
  exact isIso_of_two_composites
    (postcomp a right.hom) (postcompEquivalence a right).fullyFaithfulFunctor
    (precomp b left.hom) (precompEquivalence left b).fullyFaithfulFunctor
    α (g ◁ β) (γ ▷ f) hr hs

/-- A quasi-inverse of a specified 1-morphism, retaining the actual unit and
counit comparison maps. Native adjointification supplies their triangle law. -/
structure EquivalenceData (f : a ⟶ b) where
  /-- The chosen quasi-inverse 1-morphism of `f`. -/
  inv : b ⟶ a
  /-- The unit comparison from the identity at `a` to `f ≫ inv`. -/
  unit : 𝟙 a ≅ f ≫ inv
  /-- The counit comparison from `inv ≫ f` to the identity at `b`. -/
  counit : inv ≫ f ≅ 𝟙 b

namespace EquivalenceData

/-- Retain the given unit and counit of a native bicategorical equivalence. -/
def ofEquivalence (e : Bicategory.Equivalence a b) : EquivalenceData e.hom :=
  ⟨e.inv, e.unit, e.counit⟩

/-- Upgrade the quasi-inverse comparisons using native adjointification. -/
def toEquivalence {f : a ⟶ b} (e : EquivalenceData f) :
    Bicategory.Equivalence a b :=
  Bicategory.Equivalence.mkOfAdjointifyCounit e.unit e.counit

@[simp]
theorem toEquivalence_hom {f : a ⟶ b} (e : EquivalenceData f) :
    e.toEquivalence.hom = f := rfl

/-- The same comparison isomorphisms, reversed, give the inverse equivalence. -/
def symm {f : a ⟶ b} (e : EquivalenceData f) : EquivalenceData e.inv :=
  ⟨f, e.counit.symm, e.unit.symm⟩

/-- Quasi-inverse data exists exactly when the given arrow is the forward
arrow of a native bicategorical equivalence. -/
theorem nonempty_iff (f : a ⟶ b) :
    Nonempty (EquivalenceData f) ↔
      ∃ e : Bicategory.Equivalence a b, e.hom = f := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.toEquivalence, rfl⟩
  · rintro ⟨e, rfl⟩
    exact ⟨ofEquivalence e⟩

end EquivalenceData

/-- Horizontal inverse data for a 2-morphism. The two squares say that the
horizontal composites are identity 2-morphisms after transport along the
actual endpoint unit and counit isomorphisms. This avoids imposing strict
inverse equations on 1-morphisms in a non-strict bicategory. -/
structure HorizontalInverseData {f g : a ⟶ b} (α : f ⟶ g) where
  /-- The chosen quasi-inverse data for the source 1-morphism `f`. -/
  source : EquivalenceData f
  /-- The chosen quasi-inverse data for the target 1-morphism `g`. -/
  target : EquivalenceData g
  /-- The 2-morphism from `source.inv` to `target.inv` used in both inverse squares. -/
  inv : source.inv ⟶ target.inv
  unit_square : source.unit.hom ≫ ((α ▷ source.inv) ≫ (g ◁ inv)) = target.unit.hom
  counit_square : ((inv ▷ f) ≫ (target.inv ◁ α)) ≫ target.counit.hom = source.counit.hom

namespace HorizontalInverseData

/-- The first inverse square gives an invertible right-whiskered composite. -/
theorem right_composite_isIso {f g : a ⟶ b} {α : f ⟶ g}
    (e : HorizontalInverseData α) :
    IsIso ((α ▷ e.source.inv) ≫ (g ◁ e.inv)) := by
  have h : ((α ▷ e.source.inv) ≫ (g ◁ e.inv)) =
      e.source.unit.inv ≫ e.target.unit.hom := by
    rw [← e.unit_square]
    simp [← Category.assoc]
  rw [h]
  infer_instance

/-- The other inverse square gives an invertible left-whiskered composite. -/
theorem left_composite_isIso {f g : a ⟶ b} {α : f ⟶ g}
    (e : HorizontalInverseData α) :
    IsIso ((e.inv ▷ f) ≫ (e.target.inv ◁ α)) := by
  have h : ((e.inv ▷ f) ≫ (e.target.inv ◁ α)) =
      e.source.counit.hom ≫ e.target.counit.inv := by
    rw [← e.counit_square]
    simp [Category.assoc]
  rw [h]
  infer_instance

/-- Horizontal inverse squares imply genuine vertical invertibility.
The reflected retraction and section come from the two different squares. -/
theorem isIso {f g : a ⟶ b} {α : f ⟶ g} (e : HorizontalInverseData α) :
    IsIso α := by
  have hr : IsIso ((postcomp a e.source.inv).map α ≫ (g ◁ e.inv)) := by
    dsimp only [postcomp]
    exact e.right_composite_isIso
  have hs : IsIso ((e.inv ▷ f) ≫ (precomp b e.target.inv).map α) := by
    dsimp only [precomp]
    exact e.left_composite_isIso
  exact isIso_of_two_composites
    (postcomp a e.source.inv)
    (postcompEquivalence a e.source.symm.toEquivalence).fullyFaithfulFunctor
    (precomp b e.target.inv)
    (precompEquivalence e.target.symm.toEquivalence b).fullyFaithfulFunctor
    α (g ◁ e.inv) (e.inv ▷ f) hr hs

/-- A vertical isomorphism between equivalence arrows has a horizontal
inverse. One chosen inverse 1-morphism suffices: its identity 2-morphism is
the inverse after the target unit and counit have been transported through
the given vertical isomorphism. No final inverse outcome is assumed. -/
noncomputable def ofIsIso {f g : a ⟶ b} (α : f ⟶ g)
    (source : EquivalenceData f) [IsIso α] : HorizontalInverseData α where
  source := source
  target :=
    { inv := source.inv
      unit := source.unit ≪≫ whiskerRightIso (asIso α) source.inv
      counit := (whiskerLeftIso source.inv (asIso α)).symm ≪≫ source.counit }
  inv := 𝟙 source.inv
  unit_square := by simp
  counit_square := by simp [← Category.assoc, ← whiskerLeft_comp]

end HorizontalInverseData

/-- The two native expressions for horizontal composition agree by the
bicategory interchange law. -/
theorem horizontal_comp_exchange {f g : a ⟶ b} {r s : b ⟶ c}
    (α : f ⟶ g) (β : r ⟶ s) :
    (α ▷ r) ≫ (g ◁ β) = (f ◁ β) ≫ (α ▷ s) :=
  (whisker_exchange α β).symm

/-- Bicategorical horizontal invertibility is exactly endpoint equivalence
plus vertical invertibility. This is the inverse/interchange fact used in
JFS Lemma 2.8, with all endpoint comparison maps retained. -/
theorem horizontalInverse_iff {f g : a ⟶ b} (α : f ⟶ g) :
    Nonempty (HorizontalInverseData α) ↔
      Nonempty (EquivalenceData f) ∧ Nonempty (EquivalenceData g) ∧ IsIso α := by
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨e.source⟩, ⟨e.target⟩, e.isIso⟩
  · rintro ⟨⟨e⟩, _, hα⟩
    let _ := hα
    exact ⟨HorizontalInverseData.ofIsIso α e⟩

/-- The same criterion stated solely with native endpoint equivalences. -/
theorem horizontalInverse_iff_nativeEquivalences {f g : a ⟶ b} (α : f ⟶ g) :
    Nonempty (HorizontalInverseData α) ↔
      (∃ e : Bicategory.Equivalence a b, e.hom = f) ∧
      (∃ e : Bicategory.Equivalence a b, e.hom = g) ∧ IsIso α := by
  rw [horizontalInverse_iff, EquivalenceData.nonempty_iff,
    EquivalenceData.nonempty_iff]

end Bicategories

end CategoryTheory.Bicategory.HorizontalInverseReflection
