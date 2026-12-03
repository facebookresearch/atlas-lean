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
# Adjunctions from pointwise chosen pushouts and pullbacks

Let `L₀ ⟶ L₁, L₀ ⟶ L₂` be a span of functors and `R₁ ⟶ R₀, R₂ ⟶ R₀` a cospan.
Given two natural outer Hom equivalences, an injective objectwise central
transpose and two mate equations, pointwise pushout/pullback universal properties
give a natural Hom equivalence and hence an adjunction `P ⊣ Q`.

The functors `P, Q` and natural legs `ι₁, ι₂, π₁, π₂` are specified inputs.
The families of witnesses say that their components are pushout and pullback
squares. Mathlib's `combineCocones` and `PullbackCone.combine` assemble such
functors from chosen pointwise squares.

For three specified adjunctions, `conjugateEquiv` gives the required mate
maps. `Compatibility.ofAdjunctions` uses the equations identifying the given
cospan legs with those conjugate mates.
-/

@[expose] public section

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Adjunction.PushoutPullback

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  {L₀ L₁ L₂ P : C ⥤ D} {R₀ R₁ R₂ Q : D ⥤ C}
  (α₁ : L₀ ⟶ L₁) (α₂ : L₀ ⟶ L₂) (β₁ : R₁ ⟶ R₀) (β₂ : R₂ ⟶ R₀)

/-- Natural span and cospan legs, two natural outer Hom equivalences, and an injective
objectwise central transpose satisfying the two displayed mate equations. -/
structure Compatibility where
  /-- The injective objectwise transpose at the common endpoint. -/
  trans₀ : ∀ X Y, (L₀.obj X ⟶ Y) ↪ (X ⟶ R₀.obj Y)
  /-- The first outer Hom equivalence, with its two naturality laws. -/
  equiv₁ : CoreHomEquiv L₁ R₁
  /-- The second outer Hom equivalence, with its two naturality laws. -/
  equiv₂ : CoreHomEquiv L₂ R₂
  /-- The first comparison maps are mates. -/
  mate₁ : ∀ X Y (h : L₁.obj X ⟶ Y),
    trans₀ X Y (α₁.app X ≫ h) = equiv₁.homEquiv X Y h ≫ β₁.app Y
  /-- The second comparison maps are mates. -/
  mate₂ : ∀ X Y (h : L₂.obj X ⟶ Y),
    trans₀ X Y (α₂.app X ≫ h) = equiv₂.homEquiv X Y h ≫ β₂.app Y

variable {α₁ α₂ β₁ β₂} (s : Compatibility α₁ α₂ β₁ β₂)

/-- Evaluation at `X` and `Y` gives `HomCompatibility` for
`α₁.app X`, `α₂.app X`, `β₁.app Y` and `β₂.app Y`. -/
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

/-- The equivalence `(P.obj X ⟶ Y) ≃ (X ⟶ Q.obj Y)` obtained from
`s.objectwise X Y` and the chosen square witnesses `hP X` and `hQ Y`. -/
def Compatibility.homEquiv (X : C) (Y : D) : (P.obj X ⟶ Y) ≃ (X ⟶ Q.obj Y) :=
  (s.objectwise X Y).homEquiv (hP X) (hQ Y)

/-- The first projection satisfies
`s.homEquiv hP hQ X Y h ≫ π₁.app Y = s.equiv₁.homEquiv X Y (ι₁.app X ≫ h)`. -/
@[reassoc (attr := simp)]
theorem Compatibility.homEquiv_fst (X : C) (Y : D) (h : P.obj X ⟶ Y) :
    s.homEquiv hP hQ X Y h ≫ π₁.app Y = s.equiv₁.homEquiv X Y (ι₁.app X ≫ h) :=
  (hQ Y).lift_fst _ _ _

/-- The second projection satisfies
`s.homEquiv hP hQ X Y h ≫ π₂.app Y = s.equiv₂.homEquiv X Y (ι₂.app X ≫ h)`. -/
@[reassoc (attr := simp)]
theorem Compatibility.homEquiv_snd (X : C) (Y : D) (h : P.obj X ⟶ Y) :
    s.homEquiv hP hQ X Y h ≫ π₂.app Y = s.equiv₂.homEquiv X Y (ι₂.app X ≫ h) :=
  (hQ Y).lift_snd _ _ _

/-- The first inverse leg satisfies
`ι₁.app X ≫ (s.homEquiv hP hQ X Y).symm k = (s.equiv₁.homEquiv X Y).symm (k ≫ π₁.app Y)`. -/
@[reassoc (attr := simp)]
theorem Compatibility.inl_homEquiv_symm (X : C) (Y : D) (k : X ⟶ Q.obj Y) :
    ι₁.app X ≫ (s.homEquiv hP hQ X Y).symm k =
      (s.equiv₁.homEquiv X Y).symm (k ≫ π₁.app Y) :=
  (hP X).inl_desc _ _ _

/-- The second inverse leg satisfies
`ι₂.app X ≫ (s.homEquiv hP hQ X Y).symm k = (s.equiv₂.homEquiv X Y).symm (k ≫ π₂.app Y)`. -/
@[reassoc (attr := simp)]
theorem Compatibility.inr_homEquiv_symm (X : C) (Y : D) (k : X ⟶ Q.obj Y) :
    ι₂.app X ≫ (s.homEquiv hP hQ X Y).symm k =
      (s.equiv₂.homEquiv X Y).symm (k ≫ π₂.app Y) :=
  (hP X).inr_desc _ _ _

/-- For `f : X ⟶ X'`, inverse transposition satisfies
`(s.homEquiv hP hQ X Y).symm (f ≫ k) = P.map f ≫ (s.homEquiv hP hQ X' Y).symm k`. -/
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

/-- For `g : Y ⟶ Y'`, forward transposition satisfies
`s.homEquiv hP hQ X Y' (h ≫ g) = s.homEquiv hP hQ X Y h ≫ Q.map g`. -/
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

/-- The `CoreHomEquiv P Q` with Hom functions `s.homEquiv hP hQ` and the proved
source-inverse and target-forward naturality equations. -/
def Compatibility.coreHomEquiv : CoreHomEquiv P Q where
  homEquiv := s.homEquiv hP hQ
  homEquiv_naturality_left_symm := s.homEquiv_naturality_left_symm hP hQ
  homEquiv_naturality_right := s.homEquiv_naturality_right hP hQ

/-- The adjunction `P ⊣ Q` defined by `s.coreHomEquiv hP hQ`. Its unit at `X` is the
transpose of `𝟙 (P.obj X)`, and its counit at `Y` is the inverse transpose of `𝟙 (Q.obj Y)`. -/
def Compatibility.adjunction : P ⊣ Q :=
  mkOfHomEquiv (s.coreHomEquiv hP hQ)

/-- The adjunction has Hom equivalence
`(s.adjunction hP hQ).homEquiv X Y = s.homEquiv hP hQ X Y`. -/
@[simp]
theorem Compatibility.adjunction_homEquiv (X : C) (Y : D) :
    (s.adjunction hP hQ).homEquiv X Y = s.homEquiv hP hQ X Y :=
  congrFun (congrFun (mkOfHomEquiv_homEquiv (s.coreHomEquiv hP hQ)) X) Y

/-- The first unit projection is
`(s.adjunction hP hQ).unit.app X ≫ π₁.app (P.obj X) = s.equiv₁.homEquiv X (P.obj X) (ι₁.app X)`. -/
@[reassoc (attr := simp)]
theorem Compatibility.unit_fst (X : C) :
    (s.adjunction hP hQ).unit.app X ≫ π₁.app (P.obj X) =
      s.equiv₁.homEquiv X (P.obj X) (ι₁.app X) := by
  change s.homEquiv hP hQ X (P.obj X) (𝟙 _) ≫ π₁.app (P.obj X) = _
  rw [Compatibility.homEquiv_fst, Category.comp_id]

/-- The second unit projection is
`(s.adjunction hP hQ).unit.app X ≫ π₂.app (P.obj X) = s.equiv₂.homEquiv X (P.obj X) (ι₂.app X)`. -/
@[reassoc (attr := simp)]
theorem Compatibility.unit_snd (X : C) :
    (s.adjunction hP hQ).unit.app X ≫ π₂.app (P.obj X) =
      s.equiv₂.homEquiv X (P.obj X) (ι₂.app X) := by
  change s.homEquiv hP hQ X (P.obj X) (𝟙 _) ≫ π₂.app (P.obj X) = _
  rw [Compatibility.homEquiv_snd, Category.comp_id]

/-- The first counit leg is
`ι₁.app (Q.obj Y) ≫ (s.adjunction hP hQ).counit.app Y = (s.equiv₁.homEquiv (Q.obj Y) Y).symm (π₁.app
Y)`. -/
@[reassoc (attr := simp)]
theorem Compatibility.inl_counit (Y : D) :
    ι₁.app (Q.obj Y) ≫ (s.adjunction hP hQ).counit.app Y =
      (s.equiv₁.homEquiv (Q.obj Y) Y).symm (π₁.app Y) := by
  change ι₁.app (Q.obj Y) ≫ (s.homEquiv hP hQ (Q.obj Y) Y).symm (𝟙 _) = _
  rw [Compatibility.inl_homEquiv_symm, Category.id_comp]

/-- The second counit leg is
`ι₂.app (Q.obj Y) ≫ (s.adjunction hP hQ).counit.app Y = (s.equiv₂.homEquiv (Q.obj Y) Y).symm (π₂.app
Y)`. -/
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

/-- Conjugate mates satisfy
`b.homEquiv X Y (α.app X ≫ h) = a.homEquiv X Y h ≫ (conjugateEquiv a b α).app Y`. -/
theorem homEquiv_conjugate (a : L ⊣ R) (b : L' ⊣ R')
    (α : L' ⟶ L) (X : C) (Y : D) (h : L.obj X ⟶ Y) :
    b.homEquiv X Y (α.app X ≫ h) =
      a.homEquiv X Y h ≫ (conjugateEquiv a b α).app Y := by
  rw [homEquiv_unit, homEquiv_unit, R'.map_comp, ← Category.assoc,
    ← unit_conjugateEquiv a b α X, Category.assoc,
    ← (conjugateEquiv a b α).naturality h, Category.assoc]

namespace PushoutPullback

variable {L₀ L₁ L₂ : C ⥤ D} {R₀ R₁ R₂ : D ⥤ C}

/-- Given `aᵢ : Lᵢ ⊣ Rᵢ`, the equations
`β₁ = conjugateEquiv a₁ a₀ α₁` and `β₂ = conjugateEquiv a₂ a₀ α₂` give
`Compatibility α₁ α₂ β₁ β₂`, with central transpose `a₀.homEquiv`. -/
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
