/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Functor coherence for native homotopy preimages

The native preimage of a homotopy under a full and faithful additive
functor is inverse to the native homotopy map. These actual homotopy
data commute with identity, symmetry, transitivity and composition of
functors, for any complex shape.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v u' v' u'' v'' w

open HomologicalComplex

namespace CategoryTheory.Functor

variable {V : Type u} [Category.{v} V] [Preadditive V]
  {W : Type u'} [Category.{v'} W] [Preadditive W]
  {ι : Type w} {c : ComplexShape ι} {C A : HomologicalComplex V c}
  (Φ : V ⥤ W) [Φ.Additive]

/-- A faithful functor is injective on the actual native homotopy data. -/
theorem mapHomotopy_injective [Φ.Faithful] {f g : C ⟶ A} :
    Function.Injective (Φ.mapHomotopy : Homotopy f g → _) := by
  intro h k hk
  apply Homotopy.ext
  funext i j
  apply Φ.map_injective
  exact congrArg (fun H => H.hom i j) hk

/-- The native homotopy map preserves reflexivity. -/
@[simp]
theorem mapHomotopy_refl (f : C ⟶ A) :
    Φ.mapHomotopy (Homotopy.refl f) =
      Homotopy.refl ((Φ.mapHomologicalComplex c).map f) := by
  apply Homotopy.ext
  funext i j
  change Φ.map (0 : C.X i ⟶ A.X j) = 0
  exact Φ.map_zero

/-- The native homotopy map preserves symmetry. -/
@[simp]
theorem mapHomotopy_symm {f g : C ⟶ A} (h : Homotopy f g) :
    Φ.mapHomotopy h.symm = (Φ.mapHomotopy h).symm := by
  apply Homotopy.ext
  funext i j
  change Φ.map (-h.hom i j) = -Φ.map (h.hom i j)
  exact Φ.map_neg _

/-- The native homotopy map preserves transitivity. -/
@[simp]
theorem mapHomotopy_trans {f g k : C ⟶ A} (h : Homotopy f g) (h' : Homotopy g k) :
    Φ.mapHomotopy (h.trans h') = (Φ.mapHomotopy h).trans (Φ.mapHomotopy h') := by
  apply Homotopy.ext
  funext i j
  change Φ.map (h.hom i j + h'.hom i j) = Φ.map (h.hom i j) + Φ.map (h'.hom i j)
  exact Φ.map_add _ _

/-- Equal endpoints retain their native zero homotopy under the functor. -/
@[simp]
theorem mapHomotopy_ofEq {f g : C ⟶ A} (h : f = g) :
    Φ.mapHomotopy (Homotopy.ofEq h) =
      Homotopy.ofEq (congrArg (fun f => (Φ.mapHomologicalComplex c).map f) h) := by
  apply Homotopy.ext
  funext i j
  change Φ.map (0 : C.X i ⟶ A.X j) = 0
  exact Φ.map_zero

/-- The identity functor preserves the native homotopy itself. -/
@[simp]
theorem mapHomotopy_id {f g : C ⟶ A} (h : Homotopy f g) :
    (𝟭 V).mapHomotopy h = h := rfl

variable [Φ.Full] [Φ.Faithful]

/-- Mapping the native preimage returns the original target homotopy data. -/
@[simp]
theorem mapHomotopy_preimageHomotopy {f g : C ⟶ A}
    (h : Homotopy ((Φ.mapHomologicalComplex c).map f)
      ((Φ.mapHomologicalComplex c).map g)) :
    Φ.mapHomotopy (Φ.preimageHomotopy h) = h := by
  apply Homotopy.ext
  funext i j
  exact Φ.map_preimage (h.hom i j)

/-- The native preimage of a mapped homotopy is the original source homotopy data. -/
@[simp]
theorem preimageHomotopy_mapHomotopy {f g : C ⟶ A} (h : Homotopy f g) :
    Φ.preimageHomotopy (Φ.mapHomotopy h) = h := by
  apply Homotopy.ext
  funext i j
  exact Φ.preimage_map (h.hom i j)

/-- The native map and native preimage give an equivalence of actual homotopy data. -/
def homotopyMapEquiv (f g : C ⟶ A) : Homotopy f g ≃
    Homotopy ((Φ.mapHomologicalComplex c).map f)
      ((Φ.mapHomologicalComplex c).map g) where
  toFun := Φ.mapHomotopy
  invFun := Φ.preimageHomotopy
  left_inv := Φ.preimageHomotopy_mapHomotopy
  right_inv := Φ.mapHomotopy_preimageHomotopy

/-- The native preimage preserves reflexivity. -/
@[simp]
theorem preimageHomotopy_refl (f : C ⟶ A) :
    Φ.preimageHomotopy (Homotopy.refl ((Φ.mapHomologicalComplex c).map f)) =
      Homotopy.refl f := by
  apply mapHomotopy_injective Φ
  rw [mapHomotopy_preimageHomotopy, mapHomotopy_refl]

/-- The native preimage preserves symmetry. -/
@[simp]
theorem preimageHomotopy_symm {f g : C ⟶ A}
    (h : Homotopy ((Φ.mapHomologicalComplex c).map f)
      ((Φ.mapHomologicalComplex c).map g)) :
    Φ.preimageHomotopy h.symm = (Φ.preimageHomotopy h).symm := by
  apply mapHomotopy_injective Φ
  rw [mapHomotopy_preimageHomotopy, mapHomotopy_symm, mapHomotopy_preimageHomotopy]

/-- The native preimage preserves transitivity. -/
@[simp]
theorem preimageHomotopy_trans {f g k : C ⟶ A}
    (h : Homotopy ((Φ.mapHomologicalComplex c).map f)
      ((Φ.mapHomologicalComplex c).map g))
    (h' : Homotopy ((Φ.mapHomologicalComplex c).map g)
      ((Φ.mapHomologicalComplex c).map k)) :
    Φ.preimageHomotopy (h.trans h') =
      (Φ.preimageHomotopy h).trans (Φ.preimageHomotopy h') := by
  apply mapHomotopy_injective Φ
  rw [mapHomotopy_preimageHomotopy, mapHomotopy_trans,
    mapHomotopy_preimageHomotopy, mapHomotopy_preimageHomotopy]

/-- Native preimages retain homotopies induced by an original endpoint equality. -/
@[simp]
theorem preimageHomotopy_ofEq {f g : C ⟶ A} (h : f = g) :
    Φ.preimageHomotopy
      (Homotopy.ofEq (congrArg (fun f => (Φ.mapHomologicalComplex c).map f) h)) =
        Homotopy.ofEq h := by
  apply mapHomotopy_injective Φ
  rw [mapHomotopy_preimageHomotopy, mapHomotopy_ofEq]

/-- The identity functor has the identity native homotopy preimage. -/
@[simp]
theorem preimageHomotopy_id {f g : C ⟶ A} (h : Homotopy f g) :
    (𝟭 V).preimageHomotopy h = h := by
  apply mapHomotopy_injective (𝟭 V)
  rw [mapHomotopy_preimageHomotopy, mapHomotopy_id]

variable {U : Type u''} [Category.{v''} U] [Preadditive U]
  (Ψ : W ⥤ U) [Ψ.Additive]

/-- Composition of functors composes their actual homotopy maps. -/
theorem mapHomotopy_compFunctor {f g : C ⟶ A} (h : Homotopy f g) :
    (Φ ⋙ Ψ).mapHomotopy h = Ψ.mapHomotopy (Φ.mapHomotopy h) := rfl

/-- Composition of fully faithful functors composes their native homotopy preimages. -/
theorem preimageHomotopy_compFunctor [Ψ.Full] [Ψ.Faithful] {f g : C ⟶ A}
    (h : Homotopy (((Φ ⋙ Ψ).mapHomologicalComplex c).map f)
      (((Φ ⋙ Ψ).mapHomologicalComplex c).map g)) :
    (Φ ⋙ Ψ).preimageHomotopy h = Φ.preimageHomotopy (Ψ.preimageHomotopy h) := by
  apply mapHomotopy_injective (Φ ⋙ Ψ)
  rw [mapHomotopy_preimageHomotopy, mapHomotopy_compFunctor,
    mapHomotopy_preimageHomotopy, mapHomotopy_preimageHomotopy]

end CategoryTheory.Functor
