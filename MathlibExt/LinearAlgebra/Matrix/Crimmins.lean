/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Products of two orthogonal projections

The factors need not commute, so the product need not be self-adjoint or idempotent. Crimmins's
cubic identity detects exactly these products. The column spaces of the matrix and its conjugate
transpose supply canonical choices of the left and right factors.

## Main results

* `Matrix.eq_colProjection_mul_of_sq_eq`: the canonical factorization.
* `Matrix.exists_isStarProjection_mul_iff`: the cubic criterion.
-/

public section

namespace Matrix

open ContinuousLinearMap

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Orthogonal projection onto the column space.** For a complex rectangular matrix $T$, this
is the matrix of the orthogonal projection onto its range in the standard Euclidean inner product.

Source: J. Bhattacharjee and J. Sarkar, *Products of two orthogonal projections*, to appear in
J. Operator Theory; read in [arXiv:2411.01831v4](https://arxiv.org/pdf/2411.01831v4), §1, p. 2,
for the notation for the projection onto a closed range. Finite-dimensional ranges are closed. -/
@[expose] noncomputable def colProjection (T : Matrix m n ℂ) : Matrix m m ℂ :=
  (toEuclideanCLM (n := m) (𝕜 := ℂ)).symm T.toEuclideanLin.range.starProjection

private theorem colProjection_isStarProjection (T : Matrix m n ℂ) :
    IsStarProjection T.colProjection :=
  (isStarProjection_starProjection (U := T.toEuclideanLin.range)).map
    (toEuclideanCLM (n := m) (𝕜 := ℂ)).symm

-- For y in the range of S, the cubic identity places y − S* y in ker S. Thus S* y is exactly
-- the projection of y onto ran S*. Projecting onto ran S first does not change S*.
private theorem canonical_product {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] (S : E →L[ℂ] E) (h : S ^ 2 = S * star S * S) :
    S = S.range.starProjection * (star S).range.starProjection := by
  let P := S.range.starProjection
  let Q := (star S).range.starProjection
  have hp : star P = P := (isSelfAdjoint_starProjection S.range).star_eq
  have hq : star Q = Q := (isSelfAdjoint_starProjection (star S).range).star_eq
  have hps : P * S = S := by
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ x)
  have hsp : star S * P = star S := by simpa only [star_mul, hp] using congrArg star hps
  have hqp : Q * P = star S * P := by
    ext x
    obtain ⟨v, hv⟩ := S.range.starProjection_apply_mem x
    change Q (P x) = star S (P x)
    apply Submodule.eq_starProjection_of_mem_orthogonal (LinearMap.mem_range_self _ _)
    have hh : adjoint (star S) = S := by rw [star_eq_adjoint, adjoint_adjoint]
    rw [ContinuousLinearMap.orthogonal_range, hh]
    change S (P x - star S (P x)) = 0
    rw [show P x = S v from hv.symm, map_sub, sub_eq_zero]
    exact DFunLike.congr_fun h v
  have he := congrArg star (hqp.trans hsp)
  simpa only [star_mul, hp, hq, star_star] using he.symm

/-- **Canonical factors for a product of two orthogonal projections.** If a complex square matrix
$T$ satisfies $T^2=TT^*T$, it is the product of the orthogonal projections onto the column spaces
of $T$ and $T^*$, in that order.

Source: stated in J. Bhattacharjee and J. Sarkar, *Products of two orthogonal projections*, to
appear in J. Operator Theory; read in [arXiv:2411.01831v4](https://arxiv.org/pdf/2411.01831v4),
Theorem 2.6(2),(4), p. 6, attributed to Crimmins on p. 4. -/
theorem eq_colProjection_mul_of_sq_eq (T : Matrix n n ℂ) (h : T ^ 2 = T * Tᴴ * T) :
    T = T.colProjection * Tᴴ.colProjection := by
  let e := toEuclideanCLM (𝕜 := ℂ) (n := n)
  have ht : (e T) ^ 2 = e T * star (e T) * e T := by
    simpa only [map_pow, map_mul, ← map_star, star_eq_conjTranspose] using congrArg e h
  apply e.injective
  change e T = e (e.symm T.toEuclideanLin.range.starProjection *
    e.symm Tᴴ.toEuclideanLin.range.starProjection)
  rw [map_mul, e.apply_symm_apply, e.apply_symm_apply]
  have hstar : e Tᴴ = star (e T) := map_star e T
  have hr : (star (e T)).range = Tᴴ.toEuclideanLin.range := by rw [← hstar]; rfl
  have hleft : (e T).range = T.toEuclideanLin.range := rfl
  simpa only [hr, hleft] using canonical_product (e T) ht

/-- **Crimmins’s criterion for two orthogonal projections.** A complex square matrix $T$ is the
product of two orthogonal projections if and only if $T^2=TT^*T$.

Source: stated in J. Bhattacharjee and J. Sarkar, *Products of two orthogonal projections*, to
appear in J. Operator Theory; read in [arXiv:2411.01831v4](https://arxiv.org/pdf/2411.01831v4),
Theorem 2.6(1),(4), p. 6, attributed there to Crimmins. -/
theorem exists_isStarProjection_mul_iff (T : Matrix n n ℂ) :
    (∃ P Q : Matrix n n ℂ, IsStarProjection P ∧ IsStarProjection Q ∧ T = P * Q) ↔
      T ^ 2 = T * Tᴴ * T := by
  constructor
  · rintro ⟨P, Q, hp, hq, rfl⟩
    have hP : Pᴴ = P := hp.isSelfAdjoint.star_eq
    have hQ : Qᴴ = Q := hq.isSelfAdjoint.star_eq
    rw [conjTranspose_mul, hP, hQ, sq]
    calc
      _ = P * (Q * Q) * (P * P) * Q := by
        rw [hp.isIdempotentElem.eq, hq.isIdempotentElem.eq]; noncomm_ring
      _ = _ := by noncomm_ring
  · intro h
    exact ⟨_, _, colProjection_isStarProjection T, colProjection_isStarProjection Tᴴ,
      T.eq_colProjection_mul_of_sq_eq h⟩

end Matrix
