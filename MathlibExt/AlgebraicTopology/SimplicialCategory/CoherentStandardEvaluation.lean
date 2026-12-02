/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentRepresentables
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentCounitNaturality

/-!
# Evaluation of the standard-simplex comparison

The enriched comparison from realization of `Δ[n]` to its coherent simplex is realization of the
identity coherent-simplex chart followed by evaluation. This formula describes its action on every
inserted Hom map with endpoint equality transports. The chart sends an ordinal map to the
corresponding coherent-simplex functor.
-/

noncomputable section

universe u

open CategoryTheory Opposite MonoidalCategory
open scoped Simplicial

namespace CategoryTheory.CoherentRealization

open SimplicialEnrichment

/-- For a simplex degree `n`, the map from `Δ[n]` to the coherent nerve of `coherentSimplex n`
corresponding under Yoneda to the identity enriched functor. -/
def standardChart (n : SimplexCategory) : SSet.stdSimplex.{u}.obj n ⟶
    coherentNerveFunctor.obj (coherentSimplex.{u} n) :=
  SSet.yonedaEquiv.symm (𝟙 (coherentSimplex.{u} n))

/-- For a simplex degree `n`, the forward standard-simplex enriched comparison is `realizationMap
(standardChart n)` followed by the counit at `coherentSimplex n`. -/
theorem simplexIso_hom_evaluation (n : SimplexCategory) :
    (simplexIso.{u} n).hom = realizationMap (standardChart n) ≫ counit (coherentSimplex.{u} n) := by
  rw [simplexIso_hom_eq]
  rfl

/-- For a simplex `σ` of `Δ[n]`, coherent vertices `i,j` and equations identifying their images
with `x,y`, insertion followed by the Hom map of the standard-simplex comparison equals the
Hom map of the chart image of `σ`, transported along its evaluated endpoint equations. -/
theorem simplexIso_hom_simplexHom (n : SimplexCategory) {m : SimplexCategory}
    (σ : (SSet.stdSimplex.{u}.obj n).obj (op m)) (i j : coherentSimplex.{u} m)
    {x y : (SSet.stdSimplex.{u}.obj n) _⦋0⦌}
    (hx : vertex (SSet.stdSimplex.obj n) σ i = x) (hy : vertex (SSet.stdSimplex.obj n) σ j = y) :
    simplexHom (SSet.stdSimplex.obj n) σ i j hx hy ≫ (simplexIso.{u} n).hom.map x y =
      ((standardChart n).app (op m) σ).map i j ≫
        eqToHom (congrArg₂ (fun a b : coherentSimplex.{u} n => a ⟶[SSet.{u}] b)
          (congrArg (vertexOf (coherentSimplex.{u} n))
            (vertex_image (standardChart n) σ i hx))
          (congrArg (vertexOf (coherentSimplex.{u} n))
            (vertex_image (standardChart n) σ j hy))) := by
  have hm := realizationMap_simplexHom (standardChart n) σ i j hx hy
  have hc := counit_simplexHom_reindex (coherentSimplex.{u} n)
    ((standardChart n).app (op m) σ) i j
      (vertex_image (standardChart n) σ i hx) (vertex_image (standardChart n) σ j hy)
  change simplexHom (SSet.stdSimplex.obj n) σ i j hx hy ≫
    ((realizationMap (standardChart n)).map x y ≫ (counit (coherentSimplex.{u} n)).map
      ((standardChart n).app (op ⦋0⦌) x) ((standardChart n).app (op ⦋0⦌) y)) = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun e => e ≫ (counit (coherentSimplex.{u} n)).map
      ((standardChart n).app (op ⦋0⦌) x) ((standardChart n).app (op ⦋0⦌) y)) hm).trans hc)

/-- For a simplex operator `f : m ⟶ n`, the degree-`m` component of `standardChart n` sends the
standard-simplex element represented by `f` to `coherentSimplexMap f`. -/
theorem standardChart_operator {n m : SimplexCategory} (f : m ⟶ n) :
    (standardChart.{u} n).app (op m) (SSet.stdSimplex.objEquiv.symm f) = coherentSimplexMap f := by
  change coherentSimplexMap f ≫ 𝟙 (coherentSimplex.{u} n) = coherentSimplexMap f
  exact Category.comp_id _

end CategoryTheory.CoherentRealization
