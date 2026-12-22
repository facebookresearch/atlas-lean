/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.CofibrantlyGenerated.Colimits

/-! # The chosen working-size colimit and its original maps -/

open CategoryTheory Limits HomotopicalAlgebra

universe w v u

noncomputable section

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ)

example : HasColimitsOfSize.{w, w} C := d.hasColimitsOfSize

example {O : Type w} [LinearOrder O] : HasIterationOfShape O C := d.hasIterationOfShape

variable {J : Type w} [SmallCategory J] (F : J ⥤ C)

example : letI := d.hasCoproducts
    d.colimitCocone F = colimitCoconeOfCoequalizerAndCoproduct F := d.colimitCocone_eq F

example {i j : J} (f : i ⟶ j) :
    F.map f ≫ (d.colimitCocone F).cocone.ι.app j = (d.colimitCocone F).cocone.ι.app i :=
  d.colimitCocone_naturality F f

example (s : Cocone F) (j : J) :
    (d.colimitCocone F).cocone.ι.app j ≫ d.colimitDesc F s = s.ι.app j :=
  d.colimitDesc_fac F s j

example (s : Cocone F) (f : (d.colimitCocone F).cocone.pt ⟶ s.pt)
    (h : ∀ j, (d.colimitCocone F).cocone.ι.app j ≫ f = s.ι.app j) :
    f = d.colimitDesc F s := d.colimitDesc_uniq F s f h

variable {F} {G : J ⥤ C} (α : F ⟶ G)

example (j : J) :
    (d.colimitCocone F).cocone.ι.app j ≫ d.colimitFunctor.map α =
      α.app j ≫ (d.colimitCocone G).cocone.ι.app j := d.colimitMap_fac α j

end
