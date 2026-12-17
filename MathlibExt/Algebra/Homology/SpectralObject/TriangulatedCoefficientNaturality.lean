/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Triangulated.SpectralObject

/-!
# Coefficient transformations of triangulated spectral objects

A shift-compatible transformation \(\tau:F\to G\) of triangulated functors
acts on the original interval objects of a triangulated spectral object.
Its compatibility with the connecting map follows from the same naturality
square and native shift-commutation equation. This retains every interval
map and connecting morphism, without supplying a spectral-object map.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace CategoryTheory.Triangulated.SpectralObject

universe uC vC uD vD uI vI

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {I : Type uI} [Category.{vI} I]
  {F G H : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ] [H.CommShift ℤ]
  [F.IsTriangulated] [G.IsTriangulated] [H.IsTriangulated]

/-- **Coefficient map of interval spectral objects.** A transformation
\(\tau:F\to G\) commuting with shifts acts on each interval by \(\tau\),
and commutes with the original connecting map.

Source: derived here. -/
def mapTriangulatedFunctorNatTrans (X : SpectralObject C I)
    (τ : F ⟶ G) [NatTrans.CommShift τ ℤ] :
    X.mapTriangulatedFunctor F ⟶ X.mapTriangulatedFunctor G where
  hom := whiskerLeft X.ω₁ τ
  comm f g := by
    simp only [mapTriangulatedFunctor_δ, whiskerLeft_app]
    rw [Category.assoc, τ.shift_app_comm (1 : ℤ), ← Category.assoc,
      τ.naturality (X.δ f g), Category.assoc]

/-- **Interval component of the coefficient map.** At an interval \(S\),
the constructed map is exactly \(\tau_{X(S)}\).

Source: derived here. -/
@[simp]
theorem mapTriangulatedFunctorNatTrans_hom_app (X : SpectralObject C I)
    (τ : F ⟶ G) [NatTrans.CommShift τ ℤ] (S : ComposableArrows I 1) :
    (mapTriangulatedFunctorNatTrans X τ).hom.app S = τ.app (X.ω₁.obj S) := rfl

/-- **Identity coefficient map.** The identity transformation gives the
identity of the same mapped spectral object.

Source: derived here. -/
@[simp]
theorem mapTriangulatedFunctorNatTrans_id (X : SpectralObject C I) :
    mapTriangulatedFunctorNatTrans X (𝟙 F) = 𝟙 (X.mapTriangulatedFunctor F) := by
  apply hom_ext
  simp [mapTriangulatedFunctorNatTrans]

/-- **Composition of coefficient maps.** The transformation
\(\tau\sigma\) induces the composite of the two interval maps.

Source: derived here. -/
@[simp]
theorem mapTriangulatedFunctorNatTrans_comp (X : SpectralObject C I)
    (τ : F ⟶ G) (σ : G ⟶ H) [NatTrans.CommShift τ ℤ] [NatTrans.CommShift σ ℤ] :
    mapTriangulatedFunctorNatTrans X (τ ≫ σ) =
      mapTriangulatedFunctorNatTrans X τ ≫ mapTriangulatedFunctorNatTrans X σ := by
  apply hom_ext
  simp [mapTriangulatedFunctorNatTrans]

/-- **Object and coefficient naturality.** Mapping a spectral-object
morphism \(u:X\to Y\) commutes with the coefficient transformation.

Source: derived here. -/
@[reassoc]
theorem mapTriangulatedFunctorNatTrans_naturality {X Y : SpectralObject C I}
    (u : X ⟶ Y) (τ : F ⟶ G) [NatTrans.CommShift τ ℤ] :
    (F.mapTriangulatedSpectralObject I).map u ≫ mapTriangulatedFunctorNatTrans Y τ =
      mapTriangulatedFunctorNatTrans X τ ≫ (G.mapTriangulatedSpectralObject I).map u := by
  apply hom_ext
  apply NatTrans.ext'
  funext S
  change F.map (u.hom.app S) ≫ τ.app (Y.ω₁.obj S) =
    τ.app (X.ω₁.obj S) ≫ G.map (u.hom.app S)
  exact τ.naturality (u.hom.app S)

/-- **Coefficient isomorphism on the original intervals.** A
shift-compatible Iso \(F\cong G\) gives an Iso of mapped spectral objects
whose hom and inverse use that same coefficient Iso.

Source: derived here. -/
def mapTriangulatedFunctorCoefficientIso (X : SpectralObject C I)
    (e : F ≅ G) [NatTrans.CommShift e.hom ℤ] :
    X.mapTriangulatedFunctor F ≅ X.mapTriangulatedFunctor G where
  hom := mapTriangulatedFunctorNatTrans X e.hom
  inv := mapTriangulatedFunctorNatTrans X e.inv
  hom_inv_id := by
    rw [← mapTriangulatedFunctorNatTrans_comp, e.hom_inv_id,
      mapTriangulatedFunctorNatTrans_id]
  inv_hom_id := by
    rw [← mapTriangulatedFunctorNatTrans_comp, e.inv_hom_id,
      mapTriangulatedFunctorNatTrans_id]

end CategoryTheory.Triangulated.SpectralObject
