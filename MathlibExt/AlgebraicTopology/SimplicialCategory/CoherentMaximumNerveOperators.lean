/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentPathMaximumOperators
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Maximum maps and simplex operators

For a vertex `i` of `[n]`, the maximum functor on last paths defines a simplicial map from their
nerve to the standard simplex `Δ[n]`. Direct image of paths under an ordinal map commutes with this
maximum map, and the same equation holds after postcomposition with a map from `Δ[m]`.
-/

noncomputable section
universe u
open CategoryTheory Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.MaximumNerveOperators
open PathLastMaximum PathMaximumOperators
variable {n m : ℕ}

/-- For a vertex `i : Fin (n + 1)`, the simplicial map from the nerve of last paths at `i` to
`Δ[n]` induced by the maximum functor. -/
def maximumMap (i : Fin (n + 1)) : nerve (LastPath.{u} i) ⟶ (Δ[n] : SSet.{u}) :=
  nerveMap (maximumFunctor i) ≫ (SSet.stdSimplex.isoNerve.{u} n).inv

/-- For a `d`-simplex `p` in the nerve of last paths at `i` and vertex `j : Fin (d + 1)`, the
`j`-th vertex of its maximum image is `maximum i (p.obj j)`. -/
theorem maximumMap_vertex (i : Fin (n + 1)) {d : ℕ}
    (p : (nerve (LastPath.{u} i)) _⦋d⦌) (j : Fin (d + 1)) :
    ((maximumMap i).app (op ⦋d⦌) p) j = maximum i (p.obj j) := rfl

/-- For a simplex operator `θ : ⦋n⦌ ⟶ ⦋m⦌` and vertex `i`, the nerve of direct image of last paths
followed by the maximum map at `θ i` equals the maximum map at `i` followed by
`SSet.stdSimplex.map θ`. -/
theorem maximumMap_naturality (θ : ⦋n⦌ ⟶ ⦋m⦌) (i : Fin (n + 1)) :
    nerveMap (imageFunctor.{u} θ i) ≫ maximumMap (θ.toOrderHom i) =
      maximumMap i ≫ SSet.stdSimplex.map θ := by
  apply SSet.hom_ext
  intro q
  induction q using Opposite.rec with
  | _ q =>
    induction q using SimplexCategory.rec with
    | _ d =>
      apply ConcreteCategory.hom_ext
      intro p
      apply SSet.stdSimplex.ext
      intro j
      exact maximum_image θ i (p.obj j)

/-- For a simplicial map `τ : Δ[m] ⟶ Y`, simplex operator `θ : ⦋n⦌ ⟶ ⦋m⦌` and vertex `i`,
postcomposition by `τ` preserves the naturality equation for the maximum map. -/
theorem maximumMap_postcompose {Y : SSet.{u}} (τ : (Δ[m] : SSet.{u}) ⟶ Y)
    (θ : ⦋n⦌ ⟶ ⦋m⦌) (i : Fin (n + 1)) :
    nerveMap (imageFunctor.{u} θ i) ≫ (maximumMap (θ.toOrderHom i) ≫ τ) =
      maximumMap i ≫ (SSet.stdSimplex.map θ ≫ τ) :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ τ) (maximumMap_naturality θ i)).trans (Category.assoc _ _ _))

end CategoryTheory.CoherentRealization.MaximumNerveOperators
