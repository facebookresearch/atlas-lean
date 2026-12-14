/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedScalarFrameEdgeMaps

/-! Tests for `classical_scalar_frame_edge_maps`. -/

open CategoryTheory
open MathlibExt.DGSource
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open scoped Simplicial

universe u

variable (k : Type u) [CommRing k] (N : ShuffleAlgebraFunctor k) (S : AffineScalarSystem N)
  (R : DGFrame k (oppositeCategory (scalarCategory k))) (r : ScalarFramePoint R)
  (I : ScalarFrameInterval r) (P : StrictPerfectSystem N S) (A : CommAlgCat.{u} k)

/-- Every scalar-frame interval has its edge maps. -/
noncomputable example : ScalarFrameEdgeMaps I P A :=
  classical_scalar_frame_edge_maps k N S R r I P A

/-- The edge maps are closed. -/
example {x y : ((underivedModuliFunctor R P).obj A) _⦋0⦌} (e : SSet.Edge x y) :
    dgDifferential k 0 ((classical_scalar_frame_edge_maps k N S R r I P A).map e) = 0 :=
  (classical_scalar_frame_edge_maps k N S R r I P A).closed e

/-- Each edge map is the interval image of the edge. -/
example {x y : ((underivedModuliFunctor R P).obj A) _⦋0⦌} (e : SSet.Edge x y) :
    HEq ((classical_scalar_frame_edge_maps k N S R r I P A).map e)
      (frameEdgeModuleImage I P A e.edge) :=
  (classical_scalar_frame_edge_maps k N S R r I P A).normalized e

/-- The faces `δ 1` and `δ 0` of `⦋1⦌` are the constant maps at `0` and `1`. -/
example : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ∧
    SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 :=
  ⟨simplex_δ_one_eq_const, simplex_δ_zero_eq_const⟩
