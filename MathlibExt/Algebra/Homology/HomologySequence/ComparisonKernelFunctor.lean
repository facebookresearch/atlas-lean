/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomologySequence.ComparisonKernelMaps
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Functorial comparison kernels and isomorphism transport

Arrows between short complexes form the category of comparisons. Its morphisms
are commuting squares. The preceding homology cokernel is a functor on
short complexes, and the additional comparison kernel is a functor on arrows.

Isomorphisms of both endpoints transport these kernels with the kernel-inclusion formulas and
canonical inverse round trips. Restricting to comparisons
with a short exact source makes the connecting-kernel morphism a natural
transformation. No exactness of the target or outcome isomorphism is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.HomologySequence.ComparisonKernel

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}

/-- Comparisons of short complexes, with commuting squares as morphisms. -/
abbrev ComparisonArrow := Arrow (ShortComplex (HomologicalComplex C c))

/-- Preceding homology cokernels and their short-complex maps. -/
def cokernelTermFunctor (i : ι) : ShortComplex (HomologicalComplex C c) ⥤ C where
  obj S := cokernelTerm S i
  map α := cokernelMap α i
  map_id S := cokernelMap_id S i
  map_comp α β := cokernelMap_comp α β i

/-- The additional kernel is a functor of the comparison square. -/
def extraKernelFunctor (i : ι) : ComparisonArrow (C := C) (c := c) ⥤ C where
  obj X := extraKernel X.hom i
  map {X Y} α := extraKernelMap X.hom Y.hom α.left α.right α.w.symm i
  map_id X := extraKernelMap_id X.hom i
  map_comp {X Y Z} α β :=
    extraKernelMap_comp X.hom Y.hom Z.hom α.left α.right α.w.symm
      β.left β.right β.w.symm i

@[simp]
theorem extraKernelFunctor_obj (i : ι) (φ : ComparisonArrow (C := C) (c := c)) :
    (extraKernelFunctor i).obj φ = extraKernel φ.hom i := rfl

@[simp]
theorem extraKernelFunctor_map (i : ι) {φ ψ : ComparisonArrow (C := C) (c := c)}
    (α : φ ⟶ ψ) :
    (extraKernelFunctor i).map α =
      extraKernelMap φ.hom ψ.hom α.left α.right α.w.symm i := rfl

/-- A commuting square in the category of arrows induces the comparison-kernel map. -/
@[simp]
theorem extraKernelFunctor_map_homMk
    {S T S' T' : ShortComplex (HomologicalComplex C c)}
    (φ : S ⟶ T) (ψ : S' ⟶ T') (α : S ⟶ S') (β : T ⟶ T')
    (h : φ ≫ β = α ≫ ψ) (i : ι) :
    (extraKernelFunctor i).map
        (Arrow.homMk α β h.symm : Arrow.mk φ ⟶ Arrow.mk ψ) =
      extraKernelMap φ ψ α β h i := rfl

/-- Transport along an isomorphism of comparisons. -/
def extraKernelArrowIso (i : ι) {φ ψ : ComparisonArrow (C := C) (c := c)}
    (e : φ ≅ ψ) : extraKernel φ.hom i ≅ extraKernel ψ.hom i :=
  (extraKernelFunctor i).mapIso e

@[simp]
theorem extraKernelArrowIso_hom (i : ι) {φ ψ : ComparisonArrow (C := C) (c := c)}
    (e : φ ≅ ψ) : (extraKernelArrowIso i e).hom =
      extraKernelMap φ.hom ψ.hom e.hom.left e.hom.right e.hom.w.symm i := rfl

variable {S T S' T' S'' T'' : ShortComplex (HomologicalComplex C c)}

private theorem inverseComparisonSquare (φ : S ⟶ T) (ψ : S' ⟶ T')
    (α : S ≅ S') (β : T ≅ T') (h : φ ≫ β.hom = α.hom ≫ ψ) :
    ψ ≫ β.inv = α.inv ≫ φ := by
  apply (cancel_mono β.hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h]
  simp only [Iso.inv_hom_id_assoc]

/-- Endpoint isomorphisms induce the canonical extra-kernel isomorphism. -/
def extraKernelIsoOfEndpoints (φ : S ⟶ T) (ψ : S' ⟶ T')
    (α : S ≅ S') (β : T ≅ T') (h : φ ≫ β.hom = α.hom ≫ ψ) (i : ι) :
    extraKernel φ i ≅ extraKernel ψ i :=
  (extraKernelFunctor i).mapIso (Arrow.isoMk' φ ψ α β h.symm)

@[simp]
theorem extraKernelIsoOfEndpoints_hom (φ : S ⟶ T) (ψ : S' ⟶ T')
    (α : S ≅ S') (β : T ≅ T') (h : φ ≫ β.hom = α.hom ≫ ψ) (i : ι) :
    (extraKernelIsoOfEndpoints φ ψ α β h i).hom =
      extraKernelMap φ ψ α.hom β.hom h i := rfl

@[simp]
theorem extraKernelIsoOfEndpoints_inv (φ : S ⟶ T) (ψ : S' ⟶ T')
    (α : S ≅ S') (β : T ≅ T') (h : φ ≫ β.hom = α.hom ≫ ψ) (i : ι) :
    (extraKernelIsoOfEndpoints φ ψ α β h i).inv =
      extraKernelMap ψ φ α.inv β.inv (inverseComparisonSquare φ ψ α β h) i := rfl

@[reassoc]
theorem extraKernelIsoOfEndpoints_hom_ι (φ : S ⟶ T) (ψ : S' ⟶ T')
    (α : S ≅ S') (β : T ≅ T') (h : φ ≫ β.hom = α.hom ≫ ψ) (i : ι) :
    (extraKernelIsoOfEndpoints φ ψ α β h i).hom ≫ kernel.ι (cokernelMap ψ i) =
      kernel.ι (cokernelMap φ i) ≫ cokernelMap α.hom i :=
  extraKernelMap_ι φ ψ α.hom β.hom h i

@[reassoc]
theorem extraKernelIsoOfEndpoints_inv_ι (φ : S ⟶ T) (ψ : S' ⟶ T')
    (α : S ≅ S') (β : T ≅ T') (h : φ ≫ β.hom = α.hom ≫ ψ) (i : ι) :
    (extraKernelIsoOfEndpoints φ ψ α β h i).inv ≫ kernel.ι (cokernelMap φ i) =
      kernel.ι (cokernelMap ψ i) ≫ cokernelMap α.inv i :=
  extraKernelMap_ι ψ φ α.inv β.inv (inverseComparisonSquare φ ψ α β h) i

/-- The two kernel maps return each comparison-kernel class. -/
theorem extraKernelMap_iso_roundtrip (φ : S ⟶ T) (ψ : S' ⟶ T')
    (α : S ≅ S') (β : T ≅ T') (h : φ ≫ β.hom = α.hom ≫ ψ) (i : ι) :
    extraKernelMap φ ψ α.hom β.hom h i ≫
      extraKernelMap ψ φ α.inv β.inv (inverseComparisonSquare φ ψ α β h) i = 𝟙 _ :=
  (extraKernelIsoOfEndpoints φ ψ α β h i).hom_inv_id

theorem extraKernelMap_iso_reverse_roundtrip (φ : S ⟶ T) (ψ : S' ⟶ T')
    (α : S ≅ S') (β : T ≅ T') (h : φ ≫ β.hom = α.hom ≫ ψ) (i : ι) :
    extraKernelMap ψ φ α.inv β.inv (inverseComparisonSquare φ ψ α β h) i ≫
      extraKernelMap φ ψ α.hom β.hom h i = 𝟙 _ :=
  (extraKernelIsoOfEndpoints φ ψ α β h i).inv_hom_id

/-- Composing endpoint charts composes the canonical kernel isomorphisms. -/
theorem extraKernelIsoOfEndpoints_trans (φ : S ⟶ T) (ψ : S' ⟶ T') (χ : S'' ⟶ T'')
    (α : S ≅ S') (β : T ≅ T') (h : φ ≫ β.hom = α.hom ≫ ψ)
    (α' : S' ≅ S'') (β' : T' ≅ T'') (h' : ψ ≫ β'.hom = α'.hom ≫ χ) (i : ι) :
    (extraKernelIsoOfEndpoints φ ψ α β h i).trans
        (extraKernelIsoOfEndpoints ψ χ α' β' h' i) =
      extraKernelIsoOfEndpoints φ χ (α.trans α') (β.trans β')
        (comparisonSquare_comp φ ψ χ α.hom β.hom h α'.hom β'.hom h') i := by
  apply Iso.ext
  exact (extraKernelMap_comp φ ψ χ α.hom β.hom h α'.hom β'.hom h' i).symm

/-- First-complex homology as a functor of a comparison square. -/
def firstSourceHomologyFunctor (j : ι) : ComparisonArrow (C := C) (c := c) ⥤ C :=
  (Arrow.leftFunc : ComparisonArrow (C := C) (c := c) ⥤
      ShortComplex (HomologicalComplex C c)) ⋙
    (ShortComplex.π₁ : ShortComplex (HomologicalComplex C c) ⥤ HomologicalComplex C c) ⋙
      HomologicalComplex.homologyFunctor C c j

/-- Only source short exactness is needed for the connecting reader. -/
def sourceShortExactProperty : ObjectProperty (ComparisonArrow (C := C) (c := c)) :=
  fun φ => φ.left.ShortExact

abbrev SourceShortExactComparisons :=
  (sourceShortExactProperty (C := C) (c := c)).FullSubcategory

/-- The connecting-kernel morphism is natural on the category of source-short-exact comparisons. -/
def extraKernelReaderNatural (i j : ι) (hij : c.Rel i j) :
    (sourceShortExactProperty (C := C) (c := c)).ι ⋙ extraKernelFunctor i ⟶
      (sourceShortExactProperty (C := C) (c := c)).ι ⋙ firstSourceHomologyFunctor j where
  app X := extraKernelReader X.obj.hom X.property i j hij
  naturality {X Y} f :=
    extraKernelMap_reader X.obj.hom Y.obj.hom f.hom.left f.hom.right f.hom.w.symm
      X.property Y.property i j hij

@[simp]
theorem extraKernelReaderNatural_app (i j : ι) (hij : c.Rel i j)
    (X : SourceShortExactComparisons (C := C) (c := c)) :
    (extraKernelReaderNatural i j hij).app X =
      extraKernelReader X.obj.hom X.property i j hij := rfl

/-- The endpoint chart carries the same connecting-kernel morphism, with source exactness transported by α. -/
@[reassoc]
theorem extraKernelIsoOfEndpoints_reader (φ : S ⟶ T) (ψ : S' ⟶ T')
    (α : S ≅ S') (β : T ≅ T') (h : φ ≫ β.hom = α.hom ≫ ψ)
    (hS : S.ShortExact) (i j : ι) (hij : c.Rel i j) :
    (extraKernelIsoOfEndpoints φ ψ α β h i).hom ≫
        extraKernelReader ψ (ShortComplex.shortExact_of_iso α hS) i j hij =
      extraKernelReader φ hS i j hij ≫ HomologicalComplex.homologyMap α.hom.τ₁ j :=
  extraKernelMap_reader φ ψ α.hom β.hom h hS
    (ShortComplex.shortExact_of_iso α hS) i j hij

end HomologicalComplex.HomologySequence.ComparisonKernel
