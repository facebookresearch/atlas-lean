/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentCounitNaturality
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Coherent realization and nerve

For simplicial sets and small simplicial categories, homotopy coherent realization is left adjoint
to the homotopy coherent nerve. The unit inserts each simplex into its realization; the counit
evaluates an enriched simplex. Both composites satisfy the triangle identities on objects and Hom
simplicial sets.

## References

- Emily Riehl, *Homotopy coherent structures*, arXiv:1801.07404v1, Definition II.2.1 and Corollary
II.2.6, https://arxiv.org/abs/1801.07404v1.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization
open SimplicialEnrichment SimplicialQuiver

/-- For a simplicial set `K` and vertex `x`, evaluation at the unique vertex `zeroPoint` of the
zero simplex gives `vertex K x zeroPoint = x`. -/
theorem vertex_zero (K : SSet.{u}) (x : K _⦋0⦌) : vertex K x zeroPoint = x := by
  change K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  rw [SimplexCategory.const_eq_id]
  exact congr($(K.map_id (op ⦋0⦌)) x)

/-- For a simplex `σ` of `K`, vertices `i,j` and equations identifying their images with `x,y`,
the realization triangle fixes `simplexHom K σ i j hx hy` after transport along `vertex_zero K
x` and `vertex_zero K y`. -/
theorem realization_triangle_simplexHom (K : SSet.{u}) {n : SimplexCategory} (σ : K.obj (op n))
    (i j : coherentSimplex.{u} n) {x y : K _⦋0⦌}
    (hx : vertex K σ i = x) (hy : vertex K σ j = y) :
    (simplexHom K σ i j hx hy ≫ (realizationMap (unit K) ≫ counit (realization K)).map x y) ≫
      eqToHom (congrArg₂ (hom K) (vertex_zero K x) (vertex_zero K y)) =
        simplexHom K σ i j hx hy := by
  let η := unit K
  let hx' := vertex_image η σ i hx
  let hy' := vertex_image η σ j hy
  let Hx : vertex K σ i = vertex K x zeroPoint := congrArg (vertexOf (realization K)) hx'
  let Hy : vertex K σ j = vertex K y zeroPoint := congrArg (vertexOf (realization K)) hy'
  have hm := realizationMap_simplexHom η σ i j hx hy
  have hc := counit_simplexHom_reindex (realization K) (simplexInto K σ) i j hx' hy'
  change simplexHom (coherentNerveFunctor.obj (realization K)) (simplexInto K σ) i j hx' hy' ≫
    (counit (realization K)).map (η.app (op ⦋0⦌) x) (η.app (op ⦋0⦌) y) =
      simplexHom K σ i j rfl rfl ≫ eqToHom (congrArg₂ (hom K) Hx Hy) at hc
  have hj := (congrArg (fun t => t ≫ (counit (realization K)).map
    (η.app (op ⦋0⦌) x) (η.app (op ⦋0⦌) y)) hm).trans hc
  have hw := congrArg (fun t => t ≫ eqToHom (congrArg₂ (hom K) (vertex_zero K x) (vertex_zero K y)))
    (hj.trans (simplexHom_reindex K σ i j Hx Hy))
  change (simplexHom K σ i j hx hy ≫ ((realizationMap η).map x y ≫
    (counit (realization K)).map (η.app (op ⦋0⦌) x) (η.app (op ⦋0⦌) y))) ≫
      eqToHom (congrArg₂ (hom K) (vertex_zero K x) (vertex_zero K y)) = simplexHom K σ i j hx hy
  exact (congrArg (fun t => t ≫ eqToHom (congrArg₂ (hom K)
    (vertex_zero K x) (vertex_zero K y)))
      (Category.assoc (simplexHom K σ i j hx hy) ((realizationMap η).map x y)
        ((counit (realization K)).map (η.app (op ⦋0⦌) x) (η.app (op ⦋0⦌) y))).symm).trans
          (hw.trans (simplexHom_reindex_comp K σ i j Hx Hy (vertex_zero K x) (vertex_zero K y)))

/-- For a simplicial set `K`, realization of its unit followed by the counit at `realization K` is
the identity enriched functor. -/
theorem realization_triangle (K : SSet.{u}) :
    realizationMap (unit K) ≫ counit (realization K) = 𝟙 (realization K) := by
  refine CoherentRealization.hom_ext (funext (vertex_zero K)) ?_
  intro x y
  ext q a
  cases a with
  | mk n σ i j hx hy a =>
      exact congr($(realization_triangle_simplexHom K σ i j hx hy).app q a)

/-- Homotopy coherent realization of simplicial sets is left adjoint to the homotopy coherent
nerve of small simplicial categories. -/
def realizationAdjunction : realizationFunctor.{u} ⊣ coherentNerveFunctor where
  unit := unitNatTrans
  counit := counitNatTrans
  left_triangle_components := realization_triangle
  right_triangle_components := nerve_triangle

/-- For every simplicial set `K`, the realization adjunction unit at `K` equals its simplex
insertion map `unit K`. -/
theorem realizationAdjunction_unit (K : SSet.{u}) : realizationAdjunction.unit.app K = unit K := rfl

/-- For every small simplicial category `C`, the realization adjunction counit at `C` equals the
evaluation map `counit C`. -/
theorem realizationAdjunction_counit (C : Carrier.{u}) : realizationAdjunction.counit.app C
  = counit C := rfl

/-- For a simplicial set `K` and small simplicial category `C`, enriched functors `realization K ⟶
C` correspond naturally and bijectively to simplicial maps `K ⟶ coherentNerveFunctor.obj C`. -/
def coherentHomEquiv (K : SSet.{u}) (C : Carrier.{u}) :
    (realization K ⟶ C) ≃ (K ⟶ coherentNerveFunctor.obj C) := realizationAdjunction.homEquiv K C

end CategoryTheory.CoherentRealization
