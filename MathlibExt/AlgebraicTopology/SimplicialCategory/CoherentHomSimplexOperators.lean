/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentHomSimplex
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentMaximumNerveOperators

/-!
# Operators and enriched postcomposition on Hom simplices

For θ : [n] → [m], path direct image under its right-join extension commutes with the
front-maximum maps defining a Hom simplex. The vertex assignment is unchanged under this
operator. Strict enriched postcomposition also commutes with the last-interval maps.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.HomSimplexOperators
open SimplicialEnrichment HomSimplex PathMaximumOperators MaximumNerveOperators
variable {C D : Carrier.{u}} {n m : ℕ} (x y : C)

/-- Direct image under θ followed by a lastMap equals the lastMap of τ pulled back along θ. -/
theorem lastMap_naturality (θ : ⦋n⦌ ⟶ ⦋m⦌)
    (τ : (Δ[m] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y)) (i : Fin (n + 1)) :
    nerveMap (imageFunctor θ i) ≫ lastMap x y τ (θ.toOrderHom i) =
      lastMap x y (SSet.stdSimplex.map θ ≫ τ) i :=
  maximumMap_postcompose τ θ i

/-- The right-join extension of θ preserves the front/last vertex assignment to x and y. -/
theorem object_naturality (θ : ⦋n⦌ ⟶ ⦋m⦌) (a : Fin (n + 2)) :
    HomFrontFamily.object x y ((extension θ).toOrderHom a) = HomFrontFamily.object x y a := by
  cases a using Fin.lastCases with
  | last => rw [extension_last]; simp only [HomFrontFamily.object_last]
  | cast i => rw [extension_front]; simp only [HomFrontFamily.object_front]

/-- Postcomposing a lastMap by an enriched functor F gives the lastMap of the postcomposed Hom
simplex.
-/
theorem lastMap_postcompose (F : C ⟶ D)
    (τ : (Δ[n] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y)) (i : Fin (n + 1)) :
    lastMap x y τ i ≫ F.map x y = lastMap (F.obj x) (F.obj y) (τ ≫ F.map x y) i := by
  exact Category.assoc _ _ _

end CategoryTheory.CoherentRealization.HomSimplexOperators
