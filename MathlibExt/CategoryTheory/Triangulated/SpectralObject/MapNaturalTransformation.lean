/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Triangulated.SpectralObject

/-!
# Natural transformations on spectral objects

A shift-compatible natural transformation between triangulated functors acts
on their induced spectral-object functors. Its interval components and the
components of the induced triangle maps are the given natural transformation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComposableArrows

universe uC vC uD vD uI vI

namespace CategoryTheory.NatTrans

variable {C : Type uC} [Category.{vC} C] [HasZeroObject C] [Preadditive C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type uD} [Category.{vD} D] [HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {F G H : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ] [H.CommShift ℤ]
  [F.IsTriangulated] [G.IsTriangulated] [H.IsTriangulated]
  (I : Type uI) [Category.{vI} I]

/-- A shift-compatible transformation acts on mapped spectral objects. -/
def mapTriangulatedSpectralObject (α : F ⟶ G) [α.CommShift ℤ] :
    F.mapTriangulatedSpectralObject I ⟶ G.mapTriangulatedSpectralObject I where
  app X :=
    { hom := whiskerLeft X.ω₁ α
      comm f g := by
        change (F.map (X.δ f g) ≫ (F.commShiftIso (1 : ℤ)).hom.app (X.ω₁.obj (mk₁ f))) ≫
            (α.app (X.ω₁.obj (mk₁ f)))⟦(1 : ℤ)⟧' =
          α.app (X.ω₁.obj (mk₁ g)) ≫
            (G.map (X.δ f g) ≫ (G.commShiftIso (1 : ℤ)).hom.app (X.ω₁.obj (mk₁ f)))
        have h := NatTrans.congr_app
          (NatTrans.CommShift.shift_comm (τ := α) (1 : ℤ)) (X.ω₁.obj (mk₁ f))
        simp only [whiskerLeft_app, whiskerRight_app] at h
        rw [Category.assoc, h, ← Category.assoc, α.naturality (X.δ f g), Category.assoc] }
  naturality {X Y} φ := by
    apply CategoryTheory.Triangulated.SpectralObject.hom_ext
    apply NatTrans.ext
    funext A
    change F.map (φ.hom.app A) ≫ α.app (Y.ω₁.obj A) =
      α.app (X.ω₁.obj A) ≫ G.map (φ.hom.app A)
    exact α.naturality (φ.hom.app A)

/-- The interval component is the given transformation evaluated on that interval. -/
@[simp]
theorem mapTriangulatedSpectralObject_hom_app (α : F ⟶ G) [α.CommShift ℤ]
    (X : CategoryTheory.Triangulated.SpectralObject C I) (A : ComposableArrows I 1) :
    ((α.mapTriangulatedSpectralObject I).app X).hom.app A = α.app (X.ω₁.obj A) := rfl

/-- The action on spectral objects preserves identity transformations. -/
@[simp]
theorem mapTriangulatedSpectralObject_id :
    (𝟙 F).mapTriangulatedSpectralObject I = 𝟙 (F.mapTriangulatedSpectralObject I) := by
  apply NatTrans.ext
  funext X
  apply CategoryTheory.Triangulated.SpectralObject.hom_ext
  apply NatTrans.ext
  funext A
  rfl

/-- The action on spectral objects preserves composition. -/
@[reassoc, simp]
theorem mapTriangulatedSpectralObject_comp (α : F ⟶ G) (β : G ⟶ H)
    [α.CommShift ℤ] [β.CommShift ℤ] :
    (α ≫ β).mapTriangulatedSpectralObject I =
      α.mapTriangulatedSpectralObject I ≫ β.mapTriangulatedSpectralObject I := by
  apply NatTrans.ext
  funext X
  apply CategoryTheory.Triangulated.SpectralObject.hom_ext
  apply NatTrans.ext
  funext A
  rfl

/-- The first triangle component is the transformation on the first interval. -/
@[simp]
theorem mapTriangulatedSpectralObject_triangle_hom₁ (α : F ⟶ G) [α.CommShift ℤ]
    (X : CategoryTheory.Triangulated.SpectralObject C I)
    {i j k : I} (f : i ⟶ j) (g : j ⟶ k) :
    (CategoryTheory.Triangulated.SpectralObject.triangleMap
      ((α.mapTriangulatedSpectralObject I).app X) f g).hom₁ = α.app (X.ω₁.obj (mk₁ f)) := rfl

/-- The middle triangle component is the transformation on the composite interval. -/
@[simp]
theorem mapTriangulatedSpectralObject_triangle_hom₂ (α : F ⟶ G) [α.CommShift ℤ]
    (X : CategoryTheory.Triangulated.SpectralObject C I)
    {i j k : I} (f : i ⟶ j) (g : j ⟶ k) :
    (CategoryTheory.Triangulated.SpectralObject.triangleMap
      ((α.mapTriangulatedSpectralObject I).app X) f g).hom₂ =
        α.app (X.ω₁.obj (mk₁ (f ≫ g))) := rfl

/-- The third triangle component is the transformation on the last interval. -/
@[simp]
theorem mapTriangulatedSpectralObject_triangle_hom₃ (α : F ⟶ G) [α.CommShift ℤ]
    (X : CategoryTheory.Triangulated.SpectralObject C I)
    {i j k : I} (f : i ⟶ j) (g : j ⟶ k) :
    (CategoryTheory.Triangulated.SpectralObject.triangleMap
      ((α.mapTriangulatedSpectralObject I).app X) f g).hom₃ = α.app (X.ω₁.obj (mk₁ g)) := rfl

end CategoryTheory.NatTrans
