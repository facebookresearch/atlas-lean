/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

import MathlibExt.Algebra.Homology.SpectralSequence.Truncation
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Nonzero integer maps through successive starting-page restrictions

The sequence starts at −2 and has actual zero-differential integer pages with native
homology successor data. Truncating first to −1 and then to 3 keeps its page 4 map sending
1 to 2. Direct truncation, the functor composite and page evaluation agree on this map.
-/

noncomputable section

open CategoryTheory CategoryTheory.SpectralSequence

namespace StartPageTruncationIntegerTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev shape (_ : ℤ) := ComplexShape.up ℤ

private def K : CochainComplex C ℤ where
  X _ := Z
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private abbrev S : SpectralSequence C shape (-2) where
  page _ _ := K
  iso _ _ p _ _ :=
    (ShortComplex.HomologyData.ofZeros (K.sc p) rfl rfl).left.homologyIso

private abbrev α : S ⟶ S where
  hom r hr := 𝟙 (S.page r hr) + 𝟙 (S.page r hr)
  comm r r' p h hr := by
    change HomologicalComplex.homologyMap (𝟙 K + 𝟙 K) p ≫ (S.iso r r' p h hr).hom =
      (S.iso r r' p h hr).hom ≫ (𝟙 _ + 𝟙 _)
    simp only [HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_id,
      CategoryTheory.Preadditive.add_comp, CategoryTheory.Preadditive.comp_add,
      Category.id_comp, Category.comp_id]

private abbrev T₁ := S.truncate (-1)
private abbrev T₃ := S.truncate 3
private abbrev a₁ := truncateMap α (-1)
private abbrev a₃ := truncateMap α 3

example : T₁.truncate 3 (by omega) = T₃ :=
  S.truncate_trans (by omega) (by omega)

example : truncateMap a₁ 3 (by omega) = a₃ :=
  truncateMap_trans α (by omega) (by omega)

example : ((truncateMap a₁ 3 (by omega)).hom 4 (by omega)).f (-3) =
    (α.hom 4 (by omega)).f (-3) := rfl

example : (((truncateMap a₁ 3 (by omega)).hom 4 (by omega)).f (-3)).hom (1 : ℤ) =
    (2 : ℤ) := by
  change (1 : ℤ) + 1 = 2
  rfl

example : ((a₃.hom 4 (by omega)).f (-3)).hom (1 : ℤ) ≠ (0 : ℤ) := by
  change (1 : ℤ) + 1 ≠ 0
  decide

example : (truncationFunctor C shape (-2) (-1) (by omega)).map α ≫
    (truncationFunctor C shape (-2) (-1) (by omega)).map α =
      (truncationFunctor C shape (-2) (-1) (by omega)).map (α ≫ α) :=
  ((truncationFunctor C shape (-2) (-1) (by omega)).map_comp α α).symm

example : truncationFunctor C shape (-2) (-1) (by omega) ⋙
    truncationFunctor C shape (-1) 3 (by omega) =
      truncationFunctor C shape (-2) 3 (by omega) :=
  truncationFunctor_trans (C := C) (c := shape) (by omega) (by omega)

example : truncationFunctor C shape (-2) 3 (by omega) ⋙
    pageFunctor C shape 3 4 (by omega) = pageFunctor C shape (-2) 4 (by omega) :=
  truncationFunctor_pageFunctor (C := C) (c := shape) (by omega) 4 (by omega)

example : truncateMap (𝟙 S) 3 (by omega) = 𝟙 T₃ :=
  truncateMap_id S (by omega)

example : S.truncate (-2) (le_refl (-2)) = S := S.truncate_refl

example : (S.truncate 3).page 4 = S.page 4 := by simp

example : ((truncateMap α 3).hom 4).f (-3) = (α.hom 4).f (-3) := by simp

example : ((truncationFunctor C shape (-2) 3).map α).hom 4 = α.hom 4 := by simp

example : ((truncationFunctorTransIso (C := C) (c := shape)
    (show (-2 : ℤ) ≤ -1 by omega) (show (-1 : ℤ) ≤ 3 by omega)).hom.app S) =
      𝟙 (S.truncate 3) := by simp

example : ((truncationFunctorPageIso (C := C) (c := shape)
    (show (-2 : ℤ) ≤ 3 by omega) 4 (by omega)).hom.app S) = 𝟙 (S.page 4) := by simp

end StartPageTruncationIntegerTests
