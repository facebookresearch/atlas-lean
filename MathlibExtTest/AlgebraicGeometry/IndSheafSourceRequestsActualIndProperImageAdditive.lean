/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IndSheafSourceRequestsActualIndProperImageAdditive
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Limits.Indization.Category

/-!
# Additivity of the actual ind-sheaf images

The additivity theorems imply that both the proper direct image and the
inverse image preserve subtraction of morphisms. The ordinary-to-Ind
comparison is also tested independently on a sum of identity maps.
-/

set_option autoImplicit false

namespace MathlibExtTest.AlgebraicGeometry.IndSheafSourceRequestsActualIndProperImageAdditive

open _root_.CategoryTheory _root_.Opposite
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

example (k : Type) [Field k] (X Y : TopCat.{0})
    [CompactSheafSource k X] [CompactSheafSource k Y]
    (f : X ⟶ Y) (S : OrdinaryIndSource k X) (D : IndInverseImageSource k f S)
    (A B : IndSheaf k Y) (a b : A ⟶ B) :
    (indInverseImage k f S D).map (a - b) =
      (indInverseImage k f S D).map a - (indInverseImage k f S D).map b := by
  have := actual_ind_inverse_image_additive k X Y f S D
  exact (indInverseImage k f S D).map_sub

end MathlibExtTest.AlgebraicGeometry.IndSheafSourceRequestsActualIndProperImageAdditive
