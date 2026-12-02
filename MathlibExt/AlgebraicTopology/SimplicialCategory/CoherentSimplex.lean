/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.StrictCategory
import MathlibExt.AlgebraicTopology.CategoricalSource.NerveBasic

/-!
# Coherent simplices and the coherent nerve

The coherent simplex of an ordinal has its vertices as objects, nerves of endpoint-containing
interval-subset posets as Hom objects, and union as composition. Direct image of subsets gives its
cosimplicial structure. The coherent nerve of a simplicial category is formed by enriched functors
from these coherent simplices, with operators acting by precomposition.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.SimplicialEnrichment

/-- For a simplex degree `n`, the coherent simplex with ordinal vertices and interval-subset nerve
Hom objects, given by the simplicial thickening. -/
abbrev coherentSimplex (n : SimplexCategory) : Carrier.{u} :=
  of (SimplicialThickening (ULift.{u} (Fin (n.len + 1))))

/-- For a simplex operator `f : n ⟶ m`, the enriched functor between coherent simplices defined by
direct image of vertices and interval subsets. -/
abbrev coherentSimplexMap {n m : SimplexCategory} (f : n ⟶ m) :
    coherentSimplex.{u} n ⟶ coherentSimplex.{u} m :=
  SimplicialThickening.functor f.toOrderHom.uliftMap

/-- The cosimplicial diagram of coherent simplices, with all simplex operators acting by direct
image. -/
def coherentSimplices : SimplexCategory ⥤ Carrier.{u} where
  obj := coherentSimplex
  map f := coherentSimplexMap f
  map_id n := SimplicialThickening.functor_id (ULift (Fin (n.len + 1)))
  map_comp f g := SimplicialThickening.functor_comp f.toOrderHom.uliftMap g.toOrderHom.uliftMap

/-- The functor assigning to a small simplicial category its homotopy coherent nerve, whose
degree-`n` simplices are enriched functors from `coherentSimplex n`. -/
abbrev coherentNerveFunctor : Carrier.{u} ⥤ SSet.{u} :=
  CategoryTheory.simplicialNerveFunctor.{u, u}

/-- For a small simplicial category `C`, its coherent nerve is the simplicial nerve of
`ForgetEnrichment SSet C`. -/
theorem coherentNerve_eq_mathlib (C : Carrier.{u}) :
    coherentNerveFunctor.obj C = SimplicialNerve (ForgetEnrichment SSet.{u} C) := rfl

/-- For a small simplicial category `C` and degree `n`, an enriched functor `coherentSimplex n ⟶
C`, regarded as a coherent-nerve simplex. -/
abbrev CoherentSimplexIn (C : Carrier.{u}) (n : SimplexCategory) :=
  (coherentNerveFunctor.obj C).obj (op n)

/-- For a simplicial category `C`, simplex operator `f : n ⟶ m` and enriched `m`-simplex `σ`, the
coherent-nerve operator sends `σ` to its precomposition with `coherentSimplexMap f`. -/
theorem coherentNerve_operator (C : Carrier.{u}) {n m : SimplexCategory} (f : n ⟶ m)
    (σ : CoherentSimplexIn C m) :
    (coherentNerveFunctor.obj C).map f.op σ = (coherentSimplexMap f).comp SSet.{u} σ := rfl

/-- For an enriched functor `F : C ⟶ D`, degree `n` and enriched simplex `σ` in `C`, the coherent
nerve of `F` sends `σ` to `σ.comp SSet F`. -/
theorem coherentNerve_map (C D : Carrier.{u}) (F : C ⟶ D) (n : SimplexCategory)
    (σ : CoherentSimplexIn C n) :
    (coherentNerveFunctor.map F).app (op n) σ = σ.comp SSet.{u} F := rfl

end CategoryTheory.SimplicialEnrichment
