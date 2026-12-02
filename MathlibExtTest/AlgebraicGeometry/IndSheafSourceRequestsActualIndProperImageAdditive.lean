/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IndSheafSourceRequestsActualIndProperImageAdditive
import MathlibExt.AlgebraicGeometry.IndSheafSourceRequestsActualIndProperImageSource
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Limits.Indization.Category

/-!
# Additivity of the actual ind-sheaf images

The additivity theorems imply that both the proper direct image and the
inverse image preserve subtraction of morphisms. Separate calculations of
sums of identity maps use restricted Yoneda for the ordinary embedding and
the Kan unit for the actual inverse image on a compact generator.
-/

set_option autoImplicit false

namespace MathlibExtTest.AlgebraicGeometry.IndSheafSourceRequestsActualIndProperImageAdditive

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.AlgebraicGeometry.IndSheafKanExtensions
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafPushforwardModels
open MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels
open MathlibExt.AlgebraicGeometry.IndSheafInverseImageModels
open MathlibExt.AlgebraicGeometry.IndSheafSourceRequestsActualIndProperImageAdditive
open WantedExt.AlgebraicGeometry.IndSheafSourceRequests

example (k : Type) [Field k] (X Y : TopCat.{0})
    [CompactSheafSource k X] [CompactSheafSource k Y]
    (f : X ⟶ Y) (P : CompactPushforwardSource k f) (D : IndPushforwardSource k f P)
    (A B : IndSheaf k X) (a b : A ⟶ B) :
    (indProperImage k f P D).map (a - b) =
      (indProperImage k f P D).map a - (indProperImage k f P D).map b := by
  have := actual_ind_proper_image_additive k X Y f P D
  exact (indProperImage k f P D).map_sub

-- A sum of two ordinary identity maps acts by doubling a map out of a compact sheaf.
-- This computation uses Yoneda and the inclusion comparison, not ind-sheaf additivity.
example (k : Type) [Field k] (X : TopCat.{0}) (S : OrdinaryIndSource k X)
    (C : CompactSheaf k X) (F : OrdinarySheaf k X)
    (h : ((Ind.inclusion (CompactSheaf k X)).obj ((ordinaryToInd k X S).obj F)).obj (op C)) :
    let e := ordinaryToIndCompInclusion k X S
    let m : (compactAsOrdinary k X).obj C ⟶ F := (e.hom.app F).app (op C) h
    (e.hom.app F).app (op C)
      (((ordinaryToInd k X S ⋙ Ind.inclusion (CompactSheaf k X)).map
        (𝟙 F + 𝟙 F)).app (op C) h) = m + m := by
  dsimp only
  let e := ordinaryToIndCompInclusion k X S
  have he := congrArg (fun η => η.app (op C) h) (e.hom.naturality (𝟙 F + 𝟙 F))
  exact he.trans (by
    change ((e.hom.app F).app (op C) h) ≫ (𝟙 F + 𝟙 F) = _
    rw [Preadditive.comp_add, Category.comp_id])

-- The actual inverse image sends twice the identity of a compact generator to twice the
-- identity. Compute it using the generator action and the invertible Kan unit, without
-- using additivity of the inverse image itself.
example (k : Type) [Field k] (X Y : TopCat.{0})
    [CompactSheafSource k X] [CompactSheafSource k Y]
    (f : X ⟶ Y) (S : OrdinaryIndSource k X) (D : IndInverseImageSource k f S)
    (A : CompactSheaf k Y) :
    let K := (Ind.yoneda (C := CompactSheaf k Y)).obj A
    let I := indInverseImage k f S D
    I.map (𝟙 K + 𝟙 K) = 𝟙 (I.obj K) + 𝟙 (I.obj K) := by
  dsimp only
  let J := Ind.yoneda (C := CompactSheaf k Y)
  let I := indInverseImage k f S D
  let G := inverseImageGenerators k f S
  let η := inverseImageGeneratorUnit k f S D
  have : J.Additive := preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  have hJ : J.map (𝟙 A + 𝟙 A) = 𝟙 (J.obj A) + 𝟙 (J.obj A) := by
    rw [J.map_add, J.map_id]
  change I.map (𝟙 (J.obj A) + 𝟙 (J.obj A)) = _
  rw [← hJ]
  have := hasPointwiseLeftKanExtension_ind_yoneda G
  have := indInverseImage_isLeftKanExtension k f S D
  have hpoint := Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension I η
  have : IsIso (η.app A) := (hpoint (J.obj A)).isIso_hom_app
  have : G.Additive := inverseImageGenerators_additive k f S (ordinaryToInd_additive k X S)
  apply (cancel_epi (η.app A)).mp
  calc
    η.app A ≫ I.map (J.map (𝟙 A + 𝟙 A)) = G.map (𝟙 A + 𝟙 A) ≫ η.app A :=
      (η.naturality (𝟙 A + 𝟙 A)).symm
    _ = η.app A ≫ (𝟙 (I.obj (J.obj A)) + 𝟙 (I.obj (J.obj A))) := by
      rw [G.map_add, G.map_id, Preadditive.add_comp, Preadditive.comp_add, Category.id_comp]
      have hη := (Category.comp_id (η.app A)).symm
      exact congrArg₂ (· + ·) hη hη

example (k : Type) [Field k] (X Y : TopCat.{0})
    [CompactSheafSource k X] [CompactSheafSource k Y]
    (f : X ⟶ Y) (S : OrdinaryIndSource k X) (D : IndInverseImageSource k f S)
    (A B : IndSheaf k Y) (a b : A ⟶ B) :
    (indInverseImage k f S D).map (a - b) =
      (indInverseImage k f S D).map a - (indInverseImage k f S D).map b := by
  have := actual_ind_inverse_image_additive k X Y f S D
  exact (indInverseImage k f S D).map_sub

end MathlibExtTest.AlgebraicGeometry.IndSheafSourceRequestsActualIndProperImageAdditive
