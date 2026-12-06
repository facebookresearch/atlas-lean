/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.MvPolynomial.PairwiseNeighbourQuotient
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# Cosimplicial coordinates of based pairwise-neighbour simplices

For a simplex map `θ : [m] → [n]`, the induced algebra map goes from the coordinates of
`[m]` to those of `[n]`. It sends the coordinate of vertex `v` to the difference between
the coordinates of `θ(v)` and `θ(0)`. Accordingly, tuples in a fixed commutative algebra
are pulled back in the opposite direction by taking differences from the image of zero.

## References

See Anders Kock, *Synthetic Differential Geometry*, 2nd ed., Cambridge University Press,
2006, §I.18, the discussion of (18.1) for the faces and degeneracies of first-neighbour
simplices, and the displacement `y - x` in the proof of Theorem 18.1. In the based affine
coordinate model, selecting or repeating vertices is followed by subtracting the coordinates
of the new first vertex. The resulting algebra maps describe these based coordinates, not the
simplicial object of an arbitrary manifold.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace PairwiseNeighbour

/-- Selecting vertices along any function and subtracting the coordinates of the new
base vertex preserves the based pairwise-difference equations. -/
theorem IsBasedPairwise.rebase {A ι : Type*} [CommRing A] {m n : ℕ}
    {p : Fin (n + 1) → ι → A} (hp : IsBasedPairwise p) (θ : Fin (m + 1) → Fin (n + 1)) :
    IsBasedPairwise (fun v i ↦ p (θ v) i - p (θ 0) i) :=
  ⟨fun _ ↦ sub_self _, fun u v i j ↦ by
    simpa only [sub_sub_sub_cancel_right] using hp.difference_mul (θ u) (θ v) i j⟩

universe u v

variable (R : Type u) [CommRing R] {ι : Type v}

/-- The algebra map associated with a simplex morphism `θ : K ⟶ L`. On a block
coordinate of `K` it evaluates the corresponding vertex of `L` and subtracts the
coordinate of the image of vertex zero, even if `θ` does not preserve zero. -/
def reindex {K L : SimplexCategory} (θ : K ⟶ L) :
    CoordinateRing R K.len ι →ₐ[R] CoordinateRing R L.len ι :=
  lift ((vertex_isBasedPairwise R L.len ι).rebase θ.toOrderHom)

@[simp] theorem reindex_coord {K L : SimplexCategory} (θ : K ⟶ L) (b : Fin K.len) (i : ι) :
    reindex R θ (coord R b i) =
      vertex R (θ.toOrderHom b.succ) i - vertex R (θ.toOrderHom 0) i :=
  lift_coord _ b i

/-- Under reindexing, every vertex coordinate becomes its image coordinate minus the
image of the base coordinate, including when the vertex itself is zero. -/
theorem reindex_vertex {K L : SimplexCategory} (θ : K ⟶ L) (w : Fin (K.len + 1)) (i : ι) :
    reindex R θ (vertex R w i) =
      vertex R (θ.toOrderHom w) i - vertex R (θ.toOrderHom 0) i :=
  lift_vertex _ w i

@[simp] theorem reindex_id (K : SimplexCategory) :
    reindex (ι := ι) R (𝟙 K) = AlgHom.id R (CoordinateRing R K.len ι) := by
  apply algHom_ext
  intro b i
  simp [reindex_coord]

/-- Reindexing along a composite of simplex maps composes the algebra maps in the
same direction. The intermediate base coordinates cancel by subtraction. -/
theorem reindex_comp {K L M : SimplexCategory} (θ : K ⟶ L) (φ : L ⟶ M) :
    reindex (ι := ι) R (θ ≫ φ) = (reindex R φ).comp (reindex R θ) := by
  apply algHom_ext
  intro b i
  rw [reindex_coord, AlgHom.comp_apply, reindex_coord, map_sub, reindex_vertex, reindex_vertex]
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    sub_sub_sub_cancel_right]

variable (ι) in
/-- The cosimplicial commutative `R`-algebra of based pairwise-neighbour coordinates.
Its value on `K` has one block per nonzero vertex and its maps are the rebased
coordinate substitutions `reindex`. -/
def cosimplicial : CosimplicialObject (CommAlgCat.{max u v} R) where
  obj K := CommAlgCat.of R (CoordinateRing R K.len ι)
  map θ := CommAlgCat.ofHom (reindex R θ)
  map_id K := by
    apply CommAlgCat.hom_ext
    exact reindex_id R K
  map_comp θ φ := by
    apply CommAlgCat.hom_ext
    exact reindex_comp R θ φ

/-- On points in a commutative `R`-algebra, precomposition with a coordinate substitution
pulls the vertex tuple back along the simplex map and subtracts the image of vertex zero. -/
theorem basedPointsEquiv_comp_reindex {K L : SimplexCategory} (θ : K ⟶ L)
    {A : Type*} [CommRing A] [Algebra R A] (f : CoordinateRing R L.len ι →ₐ[R] A)
    (w : Fin (K.len + 1)) (i : ι) :
    (basedPointsEquiv (f.comp (reindex R θ))).val w i =
      (basedPointsEquiv f).val (θ.toOrderHom w) i -
        (basedPointsEquiv f).val (θ.toOrderHom 0) i := by
  rw [basedPointsEquiv_apply, AlgHom.comp_apply, reindex_vertex, map_sub,
    basedPointsEquiv_apply, basedPointsEquiv_apply]

end PairwiseNeighbour
