/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.TriangulatedCoefficientNaturality
public import Mathlib.Tactic

/-!
# Homological composition and coefficient maps of spectral objects

Mapping a triangulated spectral object through \(F\) and then a homological
functor \(H\) agrees with the original spectral object mapped through \(FH\).
The interval comparison is the functor associator, and connecting-map
compatibility is the native shift-sequence composition formula. A
shift-compatible coefficient transformation therefore acts on the original
composite spectral objects, with identity, composition and object naturality.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace CategoryTheory.Triangulated.SpectralObject

universe uC vC uD vD uA vA uI vI

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {A : Type uA} [Category.{vA} A] [Abelian A]
  {I : Type uI} [Category.{vI} I]
  (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
  (H : D ⥤ A) [H.IsHomological] [H.ShiftSequence ℤ]

/-- **Shift maps under composition.** The native shift map of \(FH\)
is the \(H\)-shift map of the same morphism after the \(F\)-shift chart.

Source: derived here. -/
theorem shiftMap_leftComp {X Y : C} {n : ℤ} (f : X ⟶ Y⟦n⟧)
    (a a' : ℤ) (h : n + a = a') :
    (F ⋙ H).shiftMap f a a' h =
      H.shiftMap (F.map f ≫ (F.commShiftIso n).hom.app Y) a a' h := by
  dsimp [Functor.shiftMap, Functor.shiftIso, Functor.shift, Functor.ShiftSequence.leftComp]
  simp only [Functor.map_comp, Category.assoc, Category.id_comp, Category.comp_id]

/-- **Connecting maps under homological composition.** The two routes
\(X\mapsto F(X)\mapsto H(F(X))\) and \(X\mapsto(FH)(X)\) retain the same
connecting map, including its original degree and shift sign.

Source: derived here. -/
theorem mapHomologicalFunctor_leftComp_delta (X : SpectralObject C I)
    {i j k : I} (f : i ⟶ j) (g : j ⟶ k) (n n' : ℤ) (h : n + 1 = n') :
    ((X.mapTriangulatedFunctor F).mapHomologicalFunctor H).δ f g n n' h =
      (X.mapHomologicalFunctor (F ⋙ H)).δ f g n n' h := by
  simp only [mapHomologicalFunctor_δ, Functor.homologySequenceδ]
  change H.shiftMap (F.map (X.δ f g) ≫ (F.commShiftIso (1 : ℤ)).hom.app _) n n' _ =
    (F ⋙ H).shiftMap (X.δ f g) n n' _
  exact (shiftMap_leftComp F H (X.δ f g) n n' (by omega)).symm

/-- **Canonical homological-composition Iso.** Its interval components
are the native associators. Connecting compatibility is earned from the
original shift maps, rather than supplied as a hypothesis.

Source: derived here. -/
def mapHomologicalFunctorLeftCompIso (X : SpectralObject C I) :
    (X.mapTriangulatedFunctor F).mapHomologicalFunctor H ≅
      X.mapHomologicalFunctor (F ⋙ H) where
  hom :=
    { hom n := (associator X.ω₁ F (H.shift n)).hom
      comm n n' h f g := by
        simpa only [Functor.associator_hom_app, Category.comp_id, Category.id_comp] using
          mapHomologicalFunctor_leftComp_delta F H X f g n n' h }
  inv :=
    { hom n := (associator X.ω₁ F (H.shift n)).inv
      comm n n' h f g := by
        simpa only [Functor.associator_inv_app, Category.comp_id, Category.id_comp] using
          (mapHomologicalFunctor_leftComp_delta F H X f g n n' h).symm }
  hom_inv_id := by
    apply Abelian.SpectralObject.Hom.ext
    funext n
    change (associator X.ω₁ F (H.shift n)).hom ≫
      (associator X.ω₁ F (H.shift n)).inv = 𝟙 _
    exact (associator X.ω₁ F (H.shift n)).hom_inv_id
  inv_hom_id := by
    apply Abelian.SpectralObject.Hom.ext
    funext n
    change (associator X.ω₁ F (H.shift n)).inv ≫
      (associator X.ω₁ F (H.shift n)).hom = 𝟙 _
    exact (associator X.ω₁ F (H.shift n)).inv_hom_id

variable {F} {G K : C ⥤ D} [G.CommShift ℤ] [G.IsTriangulated]
  [K.CommShift ℤ] [K.IsTriangulated]

/-- **Coefficient map on the original homological spectral object.**
For \(\tau:F\to G\), use the earned composition charts to retain the
original objects mapped through \(FH\) and \(GH\).

Source: derived here. -/
def mapHomologicalFunctorCoefficientNatTrans (X : SpectralObject C I)
    (τ : F ⟶ G) [NatTrans.CommShift τ ℤ] :
    X.mapHomologicalFunctor (F ⋙ H) ⟶ X.mapHomologicalFunctor (G ⋙ H) :=
  (mapHomologicalFunctorLeftCompIso F H X).inv ≫
    (mapHomologicalFunctorFunctor H I).map (mapTriangulatedFunctorNatTrans X τ) ≫
    (mapHomologicalFunctorLeftCompIso G H X).hom

/-- **Original interval component.** The constructed coefficient map
at degree \(n\) and interval \(S\) is \(H^n(\tau_{X(S)})\).

Source: derived here. -/
@[simp]
theorem mapHomologicalFunctorCoefficientNatTrans_hom_app (X : SpectralObject C I)
    (τ : F ⟶ G) [NatTrans.CommShift τ ℤ] (n : ℤ) (S : ComposableArrows I 1) :
    ((mapHomologicalFunctorCoefficientNatTrans H X τ).hom n).app S =
      (H.shift n).map (τ.app (X.ω₁.obj S)) := by
  change 𝟙 _ ≫ (H.shift n).map (τ.app (X.ω₁.obj S)) ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- **Identity coefficient on the original object.** The construction
retains the identity on every degree and interval.

Source: derived here. -/
@[simp]
theorem mapHomologicalFunctorCoefficientNatTrans_id (X : SpectralObject C I) :
    mapHomologicalFunctorCoefficientNatTrans H X (𝟙 F) =
      𝟙 (X.mapHomologicalFunctor (F ⋙ H)) := by
  apply Abelian.SpectralObject.Hom.ext
  funext n
  apply NatTrans.ext'
  funext S
  simp only [mapHomologicalFunctorCoefficientNatTrans_hom_app, NatTrans.id_app,
    Functor.map_id]

/-- **Composition of original coefficient maps.** The map associated to
\(\tau\sigma\) equals the composite of the two computed coefficient maps.

Source: derived here. -/
@[simp]
theorem mapHomologicalFunctorCoefficientNatTrans_comp (X : SpectralObject C I)
    (τ : F ⟶ G) (σ : G ⟶ K) [NatTrans.CommShift τ ℤ] [NatTrans.CommShift σ ℤ] :
    mapHomologicalFunctorCoefficientNatTrans H X (τ ≫ σ) =
      mapHomologicalFunctorCoefficientNatTrans H X τ ≫
        mapHomologicalFunctorCoefficientNatTrans H X σ := by
  apply Abelian.SpectralObject.Hom.ext
  funext n
  apply NatTrans.ext'
  funext S
  simp only [mapHomologicalFunctorCoefficientNatTrans_hom_app, NatTrans.comp_app,
    Functor.map_comp]

/-- **Object and coefficient square.** The same original interval map
commutes with \(\tau\), after applying \(H^n\).

Source: derived here. -/
@[reassoc]
theorem mapHomologicalFunctorCoefficientNatTrans_naturality
    {X Y : SpectralObject C I} (u : X ⟶ Y) (τ : F ⟶ G) [NatTrans.CommShift τ ℤ] :
    (mapHomologicalFunctorFunctor (F ⋙ H) I).map u ≫
        mapHomologicalFunctorCoefficientNatTrans H Y τ =
      mapHomologicalFunctorCoefficientNatTrans H X τ ≫
        (mapHomologicalFunctorFunctor (G ⋙ H) I).map u := by
  apply Abelian.SpectralObject.Hom.ext
  funext n
  apply NatTrans.ext'
  funext S
  change (H.shift n).map (F.map (u.hom.app S)) ≫
      ((mapHomologicalFunctorCoefficientNatTrans H Y τ).hom n).app S =
    ((mapHomologicalFunctorCoefficientNatTrans H X τ).hom n).app S ≫
      (H.shift n).map (G.map (u.hom.app S))
  rw [mapHomologicalFunctorCoefficientNatTrans_hom_app,
    mapHomologicalFunctorCoefficientNatTrans_hom_app, ← Functor.map_comp,
    ← Functor.map_comp, τ.naturality]

end CategoryTheory.Triangulated.SpectralObject
