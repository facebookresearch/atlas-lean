/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.HomotopyPushout.Naturality
public import MathlibExt.Algebra.Homology.HomotopyCofiberMappingCone
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan

/-!
# Homotopy pushouts as a functor on spans

A span is a native WalkingSpan diagram. Its signed span map is an arrow,
and the existing homotopy-cofiber functor carries this arrow to the native
cone, with its functorial identity and composition laws. The two target inclusions
are natural transformations from the left and right evaluations.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CochainComplex.HomotopyPushout

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

/-- The signed-span arrow associated to a native span diagram. -/
def spanArrowFunctor :
    (WalkingSpan ⥤ CochainComplex C ℤ) ⥤ Arrow (CochainComplex C ℤ) where
  obj F := Arrow.mk (signedSpanMap (F.map WalkingSpan.Hom.fst) (F.map WalkingSpan.Hom.snd))
  map {F G} a :=
    { left := a.app WalkingSpan.zero
      right := targetMap (a.app WalkingSpan.left) (a.app WalkingSpan.right)
      w := (signedSpanMap_targetMap
        (F.map WalkingSpan.Hom.fst) (F.map WalkingSpan.Hom.snd)
        (G.map WalkingSpan.Hom.fst) (G.map WalkingSpan.Hom.snd)
        (a.app WalkingSpan.zero) (a.app WalkingSpan.left) (a.app WalkingSpan.right)
        (a.naturality WalkingSpan.Hom.fst) (a.naturality WalkingSpan.Hom.snd)).symm }
  map_id F := by
    ext
    · rfl
    · apply biprod.hom_ext <;> simp [targetMap]
  map_comp a b := by
    ext
    · rfl
    · apply biprod.hom_ext <;> simp [targetMap, Category.assoc]

/-- The homotopy-pushout functor is the existing cofiber functor applied
to the signed-span arrow. -/
def spanFunctor :
    (WalkingSpan ⥤ CochainComplex C ℤ) ⥤ CochainComplex C ℤ :=
  spanArrowFunctor ⋙
    HomologicalComplex.homotopyCofiberFunctor (fun j : ℤ => ⟨j - 1, by simp⟩)

@[simp]
theorem spanFunctor_obj (F : WalkingSpan ⥤ CochainComplex C ℤ) :
    (spanFunctor (C := C)).obj F =
      obj (F.map WalkingSpan.Hom.fst) (F.map WalkingSpan.Hom.snd) := rfl

/-- The span functor uses precisely the native strict-square cone map. -/
theorem spanFunctor_map {F G : WalkingSpan ⥤ CochainComplex C ℤ} (a : F ⟶ G) :
    (spanFunctor (C := C)).map a =
      map (F.map WalkingSpan.Hom.fst) (F.map WalkingSpan.Hom.snd)
        (G.map WalkingSpan.Hom.fst) (G.map WalkingSpan.Hom.snd)
        (a.app WalkingSpan.zero) (a.app WalkingSpan.left) (a.app WalkingSpan.right)
        (a.naturality WalkingSpan.Hom.fst) (a.naturality WalkingSpan.Hom.snd) := by
  exact HomologicalComplex.homotopyCofiber.mapArrowHom_eq_mappingCone_map
    (fun j : ℤ => ⟨j - 1, by simp⟩) ((spanArrowFunctor (C := C)).map a)

/-- The left evaluation maps naturally into the homotopy-pushout functor. -/
def leftNatTrans :
    (CategoryTheory.Functor.evaluation WalkingSpan (CochainComplex C ℤ)).obj WalkingSpan.left ⟶
      spanFunctor (C := C) where
  app F := left (F.map WalkingSpan.Hom.fst) (F.map WalkingSpan.Hom.snd)
  naturality {F G} a := by
    rw [spanFunctor_map]
    exact (left_map
      (F.map WalkingSpan.Hom.fst) (F.map WalkingSpan.Hom.snd)
      (G.map WalkingSpan.Hom.fst) (G.map WalkingSpan.Hom.snd)
      (a.app WalkingSpan.zero) (a.app WalkingSpan.left) (a.app WalkingSpan.right)
      (a.naturality WalkingSpan.Hom.fst) (a.naturality WalkingSpan.Hom.snd)).symm

/-- The right evaluation also maps naturally into the same homotopy pushout. -/
def rightNatTrans :
    (CategoryTheory.Functor.evaluation WalkingSpan (CochainComplex C ℤ)).obj WalkingSpan.right ⟶
      spanFunctor (C := C) where
  app F := right (F.map WalkingSpan.Hom.fst) (F.map WalkingSpan.Hom.snd)
  naturality {F G} a := by
    rw [spanFunctor_map]
    exact (right_map
      (F.map WalkingSpan.Hom.fst) (F.map WalkingSpan.Hom.snd)
      (G.map WalkingSpan.Hom.fst) (G.map WalkingSpan.Hom.snd)
      (a.app WalkingSpan.zero) (a.app WalkingSpan.left) (a.app WalkingSpan.right)
      (a.naturality WalkingSpan.Hom.fst) (a.naturality WalkingSpan.Hom.snd)).symm

end CochainComplex.HomotopyPushout

