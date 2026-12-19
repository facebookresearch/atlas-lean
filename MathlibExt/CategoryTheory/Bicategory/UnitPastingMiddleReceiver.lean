/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Bicategory.UnitPastingMiddleHom

/-! The whole unit Pi hom block at two complete equal bicategory receivers. -/

@[expose] public section

namespace CategoryTheory.Bicategory

open Category

universe w v u

/-- All receivers, endpoints, coefficients and the full projected Pi preserve the middle block. -/
theorem leftUnitMiddleHom_HEq_of_receiver_eq
    {B B' : Type u} {bB : Bicategory.{w, v} B} {bB' : Bicategory.{w, v} B'}
    {a0 a1 a2 a3 a4 a5 a6 : B} {a0' a1' a2' a3' a4' a5' a6' : B'}
    (hB : B = B') (hStruct : HEq bB bB')
    (h0 : HEq a0 a0') (h1 : HEq a1 a1') (h2 : HEq a2 a2')
    (h3 : HEq a3 a3') (h4 : HEq a4 a4') (h5 : HEq a5 a5') (h6 : HEq a6 a6')
    {v : @Quiver.Hom B bB.toCategoryStruct.toQuiver a0 a5}
    {w : @Quiver.Hom B bB.toCategoryStruct.toQuiver a5 a4}
    {u : @Quiver.Hom B bB.toCategoryStruct.toQuiver a4 a2}
    {q : @Quiver.Hom B bB.toCategoryStruct.toQuiver a2 a3}
    {r : @Quiver.Hom B bB.toCategoryStruct.toQuiver a3 a1}
    {k : @Quiver.Hom B bB.toCategoryStruct.toQuiver a5 a6}
    {l : @Quiver.Hom B bB.toCategoryStruct.toQuiver a6 a3}
    {v' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a0' a5'}
    {w' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a5' a4'}
    {u' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a4' a2'}
    {q' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a2' a3'}
    {r' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a3' a1'}
    {k' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a5' a6'}
    {l' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a6' a3'}
    (hv : HEq v v')
    (hw : HEq w w')
    (hu : HEq u u')
    (hq : HEq q q')
    (hr : HEq r r')
    (hk : HEq k k')
    (hl : HEq l l')
    {theta : letI := bB; w ≫ u ≫ q ⟶ k ≫ l}
    {theta' : letI := bB'; w' ≫ u' ≫ q' ⟶ k' ≫ l'} (hTheta : HEq theta theta') :
    HEq (@leftUnitMiddleHom B bB a0 a1 a2 a3 a4 a5 a6 v w u q r k l theta)
      (@leftUnitMiddleHom B' bB' a0' a1' a2' a3' a4' a5' a6' v' w' u' q' r' k' l' theta') := by
  cases hB
  cases hStruct
  cases h0
  cases h1
  cases h2
  cases h3
  cases h4
  cases h5
  cases h6
  cases hv
  cases hw
  cases hu
  cases hq
  cases hr
  cases hk
  cases hl
  cases hTheta
  rfl

end CategoryTheory.Bicategory

#print axioms CategoryTheory.Bicategory.leftUnitMiddleHom_HEq_of_receiver_eq
