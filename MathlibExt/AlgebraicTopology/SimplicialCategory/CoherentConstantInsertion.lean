/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentHomObjects

/-!
# Constant simplices in coherent realization

For a simplicial set `K`, the insertion of a constant simplex at a vertex `x` is the constant
enriched functor at `x` in `realization K`. Constant enriched simplices remain constant after
precomposition with any simplex operator.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.ConstantInsertion
open SimplicialEnrichment

/-- For a simplicial set `K`, vertex `x` and vertex `i` of the zero simplex, `vertex K x i = x`. -/
theorem zero_vertex (K : SSet.{u}) (x : K _⦋0⦌) (i : coherentSimplex.{u} ⦋0⦌) :
    vertex K x i = x := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ i.as.down = 𝟙 ⦋0⦌ := by
    ext j : 3
    exact @Subsingleton.elim (Fin 1) inferInstance _ _
  change K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ i.as.down).op x = x
  rw [h, op_id, K.map_id]
  rfl

/-- For a simplicial set `K` and vertex `x`, the inserted zero simplex is the constant enriched
functor at `x`. -/
theorem zero (K : SSet.{u}) (x : K _⦋0⦌) :
    simplexInto K x = constantSimplex (realization K) ⦋0⦌ x := by
  have h := constant_vertexOf (realization K) (simplexInto K x)
  have hv : vertexOf (realization K) (simplexInto K x) = x := zero_vertex K x zeroPoint
  exact h.symm.trans (congrArg (constantSimplex (realization K) ⦋0⦌) hv)

/-- For a simplicial category `C`, object `x` and simplex operator `θ : n ⟶ m`, precomposition of
the constant `m`-simplex at `x` with `coherentSimplexMap θ` is the constant `n`-simplex at
`x`. -/
theorem precompose {C : Carrier.{u}} {n m : SimplexCategory} (θ : n ⟶ m) (x : C) :
    coherentSimplexMap θ ≫ constantSimplex C m x = constantSimplex C n x := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ => rfl) ?_
  intro i j
  change ((coherentSimplexMap θ).map i j ≫
    (CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} x)) ≫ 𝟙 _ =
    CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} x
  rw [Category.comp_id]
  ext q a
  rfl

/-- For a simplicial set `K`, simplex degree `n` and vertex `x`, inserting the constant
`n`-simplex obtained from `x` gives the constant enriched functor at `x` in `realization K`. -/
theorem constant (K : SSet.{u}) (n : SimplexCategory) (x : K _⦋0⦌) :
    simplexInto K (K.map (SimplexCategory.const n ⦋0⦌ 0).op x) =
      constantSimplex (realization K) n x :=
  (simplexInto_operator K (SimplexCategory.const n ⦋0⦌ 0) x).symm.trans
    ((congrArg (fun F => coherentSimplexMap (SimplexCategory.const n ⦋0⦌ 0) ≫ F)
      (zero K x)).trans (precompose (C := realization K) (SimplexCategory.const n ⦋0⦌ 0) x))

end CategoryTheory.CoherentRealization.ConstantInsertion
