/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.CGWHNativeCoendComparison

/-!
# The original weighted generator comparison in CGWH

Check the actual product isomorphism and the two original projections, as well as the
coend relation for any simplex map, without a model-category hypothesis.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v

open CategoryTheory Limits Opposite MonoidalCategory
open SSet.RealizationDiagonalGenerators

namespace CGWHNativeCoendComparisonTest

/-- The geometric tensor uses the exact CGWH realization product map. -/
theorem exact_product_map (A B : SSet.{v}) :
    (geometricTensorIso.{u, v} A B).hom =
      SSet.toCGWH.{u, v}.map (nativeTensorProdIso A B).hom ≫
        (SSet.realizationProdIsoCGWH.{u, v} A B).hom := rfl

example (X : SimplicialObject SSet.{v}) {i j : SimplexCategory} (a : i ⟶ j) :
    Limits.prod.map (𝟙 (SSet.toCGWH.{u, v}.obj (SSet.stdSimplex.obj i)))
        (SSet.toCGWH.map (X.map a.op)) ≫ geometricGenerator X i =
      Limits.prod.map (SSet.toCGWH.map (SSet.stdSimplex.map a))
        (𝟙 (SSet.toCGWH.obj (X.obj (op j)))) ≫ geometricGenerator X j :=
  geometricGenerator_condition X a

example (X Y : SimplicialObject SSet.{v}) (i : SimplexCategory) :
    geometricGenerator (X ⊗ Y) i ≫ (geometricComparison.{u, v} X Y).hom ≫ Limits.prod.fst =
      Limits.prod.map (𝟙 (SSet.toCGWH.obj (SSet.stdSimplex.obj i)))
        (SSet.toCGWH.map (CartesianMonoidalCategory.fst (X.obj (op i)) (Y.obj (op i)))) ≫
          geometricGenerator X i :=
  geometricComparison_generator_fst X Y i

example (X Y : SimplicialObject SSet.{v}) (i : SimplexCategory) :
    geometricGenerator (X ⊗ Y) i ≫ (geometricComparison.{u, v} X Y).hom ≫ Limits.prod.snd =
      Limits.prod.map (𝟙 (SSet.toCGWH.obj (SSet.stdSimplex.obj i)))
        (SSet.toCGWH.map (CartesianMonoidalCategory.snd (X.obj (op i)) (Y.obj (op i)))) ≫
          geometricGenerator Y i :=
  geometricComparison_generator_snd X Y i

end CGWHNativeCoendComparisonTest
