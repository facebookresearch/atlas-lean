/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
/-
Portions of this file are adapted from:

`SyntheticGeometry/DifferentialCohesive/RelativeFunctorAdjunction.lean`,
`SyntheticGeometry/DifferentialCohesive/RelativeFunctoriality.lean`, and
`SyntheticGeometry/DifferentialCohesive/RelativeShapeFunctoriality.lean` (SyntheticGeometry):
Copyright (c) 2026. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Original author: @toskua.
-/

module

public import MathlibExt.CategoryTheory.Adjunction.PushoutPullback
public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# An adjunction from pointwise chosen pushouts and pullbacks

Let `L₀ ⟶ L₁, L₀ ⟶ L₂` be a span of functors and `R₁ ⟶ R₀, R₂ ⟶ R₀` a cospan of functors.
Two natural Hom equivalences at the outer endpoints and an injective objectwise transpose at the
common endpoint, with the two mate equations, give an adjunction between any pointwise pushout
and pointwise pullback of these diagrams. The common-endpoint transpose needs no naturality or
surjectivity.

The pushout and pullback functors retain the caller's actual objects, maps and natural legs.
Mathlib's `combineCocones` and `PullbackCone.combine` construct such functors from arbitrary
chosen pointwise universal properties. No additional functor or limit construction is needed.

When the three primitive transposes come from adjunctions, the mate hypotheses can be
verified using Mathlib's `conjugateEquiv`. In the relative shape/flat application one outer
adjunction is the identity, while the other is shape/flat. The comparison maps still have to be
mates; an absolute adjoint string alone does not supply them.
-/

@[expose] public section

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Adjunction.PushoutPullback

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  {L₀ L₁ L₂ P : C ⥤ D} {R₀ R₁ R₂ Q : D ⥤ C}
  (α₁ : L₀ ⟶ L₁) (α₂ : L₀ ⟶ L₂) (β₁ : R₁ ⟶ R₀) (β₂ : R₂ ⟶ R₀)

/-- Exactly the natural primitive transposition and mate data needed for the pointwise
pushout/pullback adjunction. The common-endpoint transpose needs only objectwise injectivity. -/
structure Compatibility where
  /-- The injective objectwise transpose at the common endpoint. -/
  trans₀ : ∀ X Y, (L₀.obj X ⟶ Y) ↪ (X ⟶ R₀.obj Y)
  /-- The first primitive equivalence, with its two naturality laws. -/
  equiv₁ : CoreHomEquiv L₁ R₁
  /-- The second primitive equivalence, with its two naturality laws. -/
  equiv₂ : CoreHomEquiv L₂ R₂
  /-- The first comparison maps are mates. -/
  mate₁ : ∀ X Y (h : L₁.obj X ⟶ Y),
    trans₀ X Y (α₁.app X ≫ h) = equiv₁.homEquiv X Y h ≫ β₁.app Y
  /-- The second comparison maps are mates. -/
  mate₂ : ∀ X Y (h : L₂.obj X ⟶ Y),
    trans₀ X Y (α₂.app X ≫ h) = equiv₂.homEquiv X Y h ≫ β₂.app Y

variable {α₁ α₂ β₁ β₂} (s : Compatibility α₁ α₂ β₁ β₂)

/-- The primitive data at one pair of objects, retaining the exact component maps. -/
def Compatibility.objectwise (X : C) (Y : D) :
    HomCompatibility (α₁.app X) (α₂.app X) (β₁.app Y) (β₂.app Y) X Y where
  trans₀ := s.trans₀ X Y
  equiv₁ := s.equiv₁.homEquiv X Y
  equiv₂ := s.equiv₂.homEquiv X Y
  mate₁ := s.mate₁ X Y
  mate₂ := s.mate₂ X Y

variable {ι₁ : L₁ ⟶ P} {ι₂ : L₂ ⟶ P} {π₁ : Q ⟶ R₁} {π₂ : Q ⟶ R₂}
  (hP : ∀ X, IsPushout (α₁.app X) (α₂.app X) (ι₁.app X) (ι₂.app X))
  (hQ : ∀ Y, IsPullback (π₁.app Y) (π₂.app Y) (β₁.app Y) (β₂.app Y))

/-- The Hom equivalence on the caller's actual pushout and pullback functor objects. -/
def Compatibility.homEquiv (X : C) (Y : D) : (P.obj X ⟶ Y) ≃ (X ⟶ Q.obj Y) :=
  (s.objectwise X Y).homEquiv (hP X) (hQ Y)

/-- The first projection of the full forward transpose. -/
@[reassoc (attr := simp)]
theorem Compatibility.homEquiv_fst (X : C) (Y : D) (h : P.obj X ⟶ Y) :
    s.homEquiv hP hQ X Y h ≫ π₁.app Y = s.equiv₁.homEquiv X Y (ι₁.app X ≫ h) :=
  (hQ Y).lift_fst _ _ _

/-- The second projection of the full forward transpose. -/
@[reassoc (attr := simp)]
theorem Compatibility.homEquiv_snd (X : C) (Y : D) (h : P.obj X ⟶ Y) :
    s.homEquiv hP hQ X Y h ≫ π₂.app Y = s.equiv₂.homEquiv X Y (ι₂.app X ≫ h) :=
  (hQ Y).lift_snd _ _ _

/-- The first leg of the full inverse transpose. -/
@[reassoc (attr := simp)]
theorem Compatibility.inl_homEquiv_symm (X : C) (Y : D) (k : X ⟶ Q.obj Y) :
    ι₁.app X ≫ (s.homEquiv hP hQ X Y).symm k =
      (s.equiv₁.homEquiv X Y).symm (k ≫ π₁.app Y) :=
  (hP X).inl_desc _ _ _

/-- The second leg of the full inverse transpose. -/
@[reassoc (attr := simp)]
theorem Compatibility.inr_homEquiv_symm (X : C) (Y : D) (k : X ⟶ Q.obj Y) :
    ι₂.app X ≫ (s.homEquiv hP hQ X Y).symm k =
      (s.equiv₂.homEquiv X Y).symm (k ≫ π₂.app Y) :=
  (hP X).inr_desc _ _ _

/-- Inverse transposition is natural in the source. This uses naturality of the two outer
primitive equivalences and the two actual pushout inclusions. -/
theorem Compatibility.homEquiv_naturality_left_symm
    {X X' : C} {Y : D} (f : X ⟶ X') (k : X' ⟶ Q.obj Y) :
    (s.homEquiv hP hQ X Y).symm (f ≫ k) =
      P.map f ≫ (s.homEquiv hP hQ X' Y).symm k := by
  apply (hP X).hom_ext
  · rw [Compatibility.inl_homEquiv_symm, Category.assoc,
      s.equiv₁.homEquiv_naturality_left_symm, ← Category.assoc, ← ι₁.naturality,
      Category.assoc, Compatibility.inl_homEquiv_symm]
  · rw [Compatibility.inr_homEquiv_symm, Category.assoc,
      s.equiv₂.homEquiv_naturality_left_symm, ← Category.assoc, ← ι₂.naturality,
      Category.assoc, Compatibility.inr_homEquiv_symm]

/-- Forward transposition is natural in the target. This uses naturality of the two outer
primitive equivalences and the two actual pullback projections. -/
theorem Compatibility.homEquiv_naturality_right
    {X : C} {Y Y' : D} (h : P.obj X ⟶ Y) (g : Y ⟶ Y') :
    s.homEquiv hP hQ X Y' (h ≫ g) =
      s.homEquiv hP hQ X Y h ≫ Q.map g := by
  apply (hQ Y').hom_ext
  · rw [Compatibility.homEquiv_fst, ← Category.assoc,
      s.equiv₁.homEquiv_naturality_right, Category.assoc, π₁.naturality,
      ← Category.assoc, Compatibility.homEquiv_fst]
  · rw [Compatibility.homEquiv_snd, ← Category.assoc,
      s.equiv₂.homEquiv_naturality_right, Category.assoc, π₂.naturality,
      ← Category.assoc, Compatibility.homEquiv_snd]

/-- The chosen-square Hom equivalence with its proved naturality laws. Mathlib's
`CoreHomEquiv` API also gives forward source and inverse target naturality. -/
def Compatibility.coreHomEquiv : CoreHomEquiv P Q where
  homEquiv := s.homEquiv hP hQ
  homEquiv_naturality_left_symm := s.homEquiv_naturality_left_symm hP hQ
  homEquiv_naturality_right := s.homEquiv_naturality_right hP hQ

/-- The pointwise chosen pushout functor is left adjoint to the pointwise chosen pullback
functor, under the explicit primitive naturality and mate hypotheses. -/
def Compatibility.adjunction : P ⊣ Q :=
  mkOfHomEquiv (s.coreHomEquiv hP hQ)

/-- The resulting adjunction uses precisely the chosen-square Hom equivalence. -/
@[simp]
theorem Compatibility.adjunction_homEquiv (X : C) (Y : D) :
    (s.adjunction hP hQ).homEquiv X Y = s.homEquiv hP hQ X Y :=
  congrFun (congrFun (mkOfHomEquiv_homEquiv (s.coreHomEquiv hP hQ)) X) Y

/-- The first unit projection retains the first actual pushout inclusion. -/
@[reassoc (attr := simp)]
theorem Compatibility.unit_fst (X : C) :
    (s.adjunction hP hQ).unit.app X ≫ π₁.app (P.obj X) =
      s.equiv₁.homEquiv X (P.obj X) (ι₁.app X) := by
  change s.homEquiv hP hQ X (P.obj X) (𝟙 _) ≫ π₁.app (P.obj X) = _
  rw [Compatibility.homEquiv_fst, Category.comp_id]

/-- The second unit projection retains the second actual pushout inclusion. -/
@[reassoc (attr := simp)]
theorem Compatibility.unit_snd (X : C) :
    (s.adjunction hP hQ).unit.app X ≫ π₂.app (P.obj X) =
      s.equiv₂.homEquiv X (P.obj X) (ι₂.app X) := by
  change s.homEquiv hP hQ X (P.obj X) (𝟙 _) ≫ π₂.app (P.obj X) = _
  rw [Compatibility.homEquiv_snd, Category.comp_id]

/-- The first counit leg retains the first actual pullback projection. -/
@[reassoc (attr := simp)]
theorem Compatibility.inl_counit (Y : D) :
    ι₁.app (Q.obj Y) ≫ (s.adjunction hP hQ).counit.app Y =
      (s.equiv₁.homEquiv (Q.obj Y) Y).symm (π₁.app Y) := by
  change ι₁.app (Q.obj Y) ≫ (s.homEquiv hP hQ (Q.obj Y) Y).symm (𝟙 _) = _
  rw [Compatibility.inl_homEquiv_symm, Category.id_comp]

/-- The second counit leg retains the second actual pullback projection. -/
@[reassoc (attr := simp)]
theorem Compatibility.inr_counit (Y : D) :
    ι₂.app (Q.obj Y) ≫ (s.adjunction hP hQ).counit.app Y =
      (s.equiv₂.homEquiv (Q.obj Y) Y).symm (π₂.app Y) := by
  change ι₂.app (Q.obj Y) ≫ (s.homEquiv hP hQ (Q.obj Y) Y).symm (𝟙 _) = _
  rw [Compatibility.inr_homEquiv_symm, Category.id_comp]

end CategoryTheory.Adjunction.PushoutPullback

namespace CategoryTheory.Adjunction

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  {L L' : C ⥤ D} {R R' : D ⥤ C}

/-- The componentwise Hom mate equation for Mathlib's conjugation of natural transformations.
It is the naturality square of the primitive Hom equivalences. -/
theorem homEquiv_conjugate (a : L ⊣ R) (b : L' ⊣ R')
    (α : L' ⟶ L) (X : C) (Y : D) (h : L.obj X ⟶ Y) :
    b.homEquiv X Y (α.app X ≫ h) =
      a.homEquiv X Y h ≫ (conjugateEquiv a b α).app Y := by
  rw [homEquiv_unit, homEquiv_unit, R'.map_comp, ← Category.assoc,
    ← unit_conjugateEquiv a b α X, Category.assoc,
    ← (conjugateEquiv a b α).naturality h, Category.assoc]

namespace PushoutPullback

variable {L₀ L₁ L₂ : C ⥤ D} {R₀ R₁ R₂ : D ⥤ C}

/-- Three supplied adjunctions yield primitive compatibility when the two actual cospan maps
are the conjugate mates of the two span maps. The resulting relative adjunction is a theorem,
rather than an additional input. -/
def Compatibility.ofAdjunctions (a₀ : L₀ ⊣ R₀) (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂)
    (α₁ : L₀ ⟶ L₁) (α₂ : L₀ ⟶ L₂) (β₁ : R₁ ⟶ R₀) (β₂ : R₂ ⟶ R₀)
    (h₁ : β₁ = conjugateEquiv a₁ a₀ α₁) (h₂ : β₂ = conjugateEquiv a₂ a₀ α₂) :
    Compatibility α₁ α₂ β₁ β₂ where
  trans₀ X Y := (a₀.homEquiv X Y).toEmbedding
  equiv₁ :=
    { homEquiv := a₁.homEquiv
      homEquiv_naturality_left_symm := a₁.homEquiv_naturality_left_symm
      homEquiv_naturality_right := a₁.homEquiv_naturality_right }
  equiv₂ :=
    { homEquiv := a₂.homEquiv
      homEquiv_naturality_left_symm := a₂.homEquiv_naturality_left_symm
      homEquiv_naturality_right := a₂.homEquiv_naturality_right }
  mate₁ X Y h := by rw [h₁]; exact homEquiv_conjugate a₁ a₀ α₁ X Y h
  mate₂ X Y h := by rw [h₂]; exact homEquiv_conjugate a₂ a₀ α₂ X Y h

end PushoutPullback

end CategoryTheory.Adjunction
