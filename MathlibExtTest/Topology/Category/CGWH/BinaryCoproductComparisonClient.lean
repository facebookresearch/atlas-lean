/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Category.CGWH.BinaryCoproductComparison
import MathlibExt.Topology.Category.CGWH.Point

/-!
# Client: binary coproducts of CGWH spaces in topological spaces

For CGWH spaces `X` and `Y`, the comparison `cgwhToTop.obj X ⨿ cgwhToTop.obj Y ≅
cgwhToTop.obj (X ⨿ Y)` matches the two topological injections with `cgwhToTop.map coprod.inl` and
`cgwhToTop.map coprod.inr`, and the image of the chosen cofan with these literal injections is a
colimit. The case `X = CGWH.point` (adjoining a disjoint point to `Y`) is spelled out.
-/

open CategoryTheory Limits

namespace BinaryCoproductComparisonClient

open CGWH

variable (X Y : CGWH.{0, 0})

/-- Both literal injections, forwards. -/
example :
    coprod.inl ≫ (binaryCoproductComparison X Y).hom = cgwhToTop.map (coprod.inl : X ⟶ X ⨿ Y) ∧
      coprod.inr ≫ (binaryCoproductComparison X Y).hom =
        cgwhToTop.map (coprod.inr : Y ⟶ X ⨿ Y) :=
  ⟨inl_binaryCoproductComparison_hom X Y, inr_binaryCoproductComparison_hom X Y⟩

/-- Both literal injections, backwards through the inverse comparison. -/
example :
    cgwhToTop.map (coprod.inl : X ⟶ X ⨿ Y) ≫ (binaryCoproductComparison X Y).inv = coprod.inl ∧
      cgwhToTop.map (coprod.inr : Y ⟶ X ⨿ Y) ≫ (binaryCoproductComparison X Y).inv =
        coprod.inr :=
  ⟨(Iso.comp_inv_eq _).2 (inl_binaryCoproductComparison_hom X Y).symm,
    (Iso.comp_inv_eq _).2 (inr_binaryCoproductComparison_hom X Y).symm⟩

/-- A map out of `cgwhToTop.obj (X ⨿ Y)` is determined by its composites with the two literal
injections. -/
example {W : TopCat.{0}} (f g : cgwhToTop.obj (X ⨿ Y) ⟶ W)
    (h₁ : cgwhToTop.map coprod.inl ≫ f = cgwhToTop.map coprod.inl ≫ g)
    (h₂ : cgwhToTop.map coprod.inr ≫ f = cgwhToTop.map coprod.inr ≫ g) : f = g :=
  BinaryCofan.IsColimit.hom_ext (isColimitBinaryCofanMapInlInr X Y) h₁ h₂

/-- Two distinct summands: a disjoint point and `Y`. The image of the chosen cofan is a colimit. -/
noncomputable example :
    IsColimit (BinaryCofan.mk (cgwhToTop.map (coprod.inl : CGWH.point ⟶ CGWH.point ⨿ Y))
      (cgwhToTop.map (coprod.inr : Y ⟶ CGWH.point ⨿ Y))) :=
  isColimitBinaryCofanMapInlInr CGWH.point Y

/-- Any two maps out of the point-plus-`Y` coproduct agreeing on both literal injections agree. -/
example {W : TopCat.{0}} (f g : cgwhToTop.obj (CGWH.point ⨿ Y) ⟶ W)
    (h₁ : cgwhToTop.map coprod.inl ≫ f = cgwhToTop.map coprod.inl ≫ g)
    (h₂ : cgwhToTop.map coprod.inr ≫ f = cgwhToTop.map coprod.inr ≫ g) : f = g :=
  BinaryCofan.IsColimit.hom_ext (isColimitBinaryCofanMapInlInr CGWH.point Y) h₁ h₂

end BinaryCoproductComparisonClient
