/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import MathlibExt.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Orthogonal block form of a real isometry squaring to minus the identity
-/

@[expose] public section

open Module Submodule
open scoped InnerProductSpace

namespace LinearIsometryEquiv

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Half-dimensional block form of an orthogonal square root of minus the identity.**
Let $J$ be an orthogonal transformation of a finite-dimensional real inner product space $V$
with $J^2=-I$. There is a subspace $E$ with $2\dim E=\dim V$ and $J(E)=E^\perp$. There is a
linear isometry $U$ of $E$ onto $E^\perp$ for which $J(x+y)=-U^*y+Ux$ whenever $x\in E$ and
$y\in E^\perp$. Thus the diagonal blocks of $J$ vanish and the off-diagonal blocks are $-U^*$
and $U$ in the orthogonal decomposition $V=E\oplus E^\perp$.

Source: M. Wimmer, *Algorithm 923: Efficient numerical computation of the Pfaffian for dense
and banded skew-symmetric matrices*, ACM Transactions on Mathematical Software 38 (2012),
article 30 (https://doi.org/10.1145/2331130.2331138), read in arXiv:1102.3440v2, §I.B,
(11)–(12), and §I.C, p. 3 (https://arxiv.org/pdf/1102.3440v2#page=3), gives the two-plane
block form for skew-symmetric matrices and describes the real orthogonal similarity form. The
specialization to an orthogonal map squaring to $-I$, the half-dimensional subspace and the
pointwise isometry formula, including dimension zero, are derived here.
See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 5, §8. -/
theorem exists_half_dimensional_block_form_of_sq_neg_id (J : V ≃ₗᵢ[ℝ] V)
    (hJ : ∀ v, J (J v) = -v) :
    ∃ (E : Submodule ℝ V) (U : E ≃ₗᵢ[ℝ] ↥Eᗮ),
      2 * finrank ℝ E = finrank ℝ V ∧ E.map J.toLinearMap = Eᗮ ∧
      ∀ (x : E) (y : Eᗮ), J ((x : V) + (y : V)) =
        -((LinearMap.adjoint U.toLinearMap y : E) : V) + (U x : V) := by
  let B : LinearMap.BilinForm ℝ V := (innerₗ V).comp J.toLinearMap
  have hAlt : B.IsAlt := by
    intro v
    change ⟪J v, v⟫_ℝ = 0
    have h := J.inner_map_map v (J v)
    rw [hJ, inner_neg_right] at h
    linarith [real_inner_comm v (J v)]
  have hNondeg : B.Nondegenerate := by
    constructor
    · intro x h
      exact J.map_eq_zero_iff.mp (inner_self_eq_zero.mp (h (J x)))
    · intro y h
      have hy := h (J.symm y)
      change ⟪J (J.symm y), y⟫_ℝ = 0 at hy
      simpa using hy
  -- Only the Lagrangian span of the first half is used; the basis need not be orthonormal.
  obtain ⟨n, b, hb⟩ := LinearMap.BilinForm.exists_isSymplecticBasis hAlt hNondeg
  let E := span ℝ (Set.range (b ∘ Sum.inl))
  have hL : B.IsLagrangian E := hb.isLagrangian_span_range_inl hAlt
  have hdim := ((LinearMap.BilinForm.isLagrangian_iff_isTotallyIsotropic_and_two_mul_finrank_eq
    hNondeg).mp hL).2
  -- The symplectic orthogonal of E is the ordinary orthogonal complement of J(E).
  have hperp : (E.map J.toLinearMap)ᗮ = E := by
    trans B.orthogonal E
    · ext y
      constructor
      · intro hy u hu; exact hy _ ⟨u, hu, rfl⟩
      · rintro hy _ ⟨u, hu, rfl⟩; exact hy u hu
    · exact hL
  have hmap : E.map J.toLinearMap = Eᗮ := by
    simpa only [Submodule.orthogonal_orthogonal] using congrArg (fun K : Submodule ℝ V => Kᗮ) hperp
  let U : E ≃ₗᵢ[ℝ] ↥Eᗮ := (J.submoduleMap E).trans (LinearIsometryEquiv.ofEq _ _ hmap)
  have hU (x : E) : (U x : V) = J x := rfl
  refine ⟨E, U, hdim, hmap, fun x y => ?_⟩
  have hy : (y : V) = J (U.symm y) := by rw [← hU, U.apply_symm_apply]
  rw [map_add, U.adjoint_toLinearMap_eq_symm, hU x, hy, hJ, add_comm]
  rfl

end LinearIsometryEquiv
