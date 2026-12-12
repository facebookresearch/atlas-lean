/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Module.Projective

/-!
# Full orthogonal polar factors of real operators

Let $T$ be an endomorphism of a finite-dimensional real inner product space, and let $P$ be the
positive square root of $T^*T$. The isometry taking $Px$ to $Tx$ on the range of $P$ extends
to an orthogonal transformation of the whole space. This does not require $P$ to be
invertible and does not select a canonical extension.
-/

@[expose] public section

namespace LinearMap

open Module
open scoped MatrixOrder

/-- **Real polar decomposition with a full orthogonal factor.** Let $T$ be an endomorphism of
a finite-dimensional real inner product space $E$. There exist a surjective linear isometry
$U:E\to E$ and a positive semidefinite endomorphism $P$ with $P^2=T^*T$ and $T=U\circ P$.
No invertibility assumption on $T$ is needed.

Source: S. Treil, *Linear Algebra Done Wrong*, 2017, Ch. 6, §3.2, Theorem 3.5, p. 172,
with proof on p. 173 (https://www.math.brown.edu/streil/papers/LADW/LADW_2017-09-04.pdf#page=182),
for the real case. -/
theorem exists_orthogonal_positive_polar_real {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (T : End ℝ E) :
    ∃ (U : E ≃ₗᵢ[ℝ] E) (P : End ℝ E), P.IsPositive ∧ P * P = T.adjoint * T ∧
      T = U.toLinearEquiv.toLinearMap ∘ₗ P := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let M := LinearMap.toMatrixOrthonormal b
  let G := M (T.adjoint * T)
  have hG : G.PosSemidef := (posSemidef_toMatrix_iff b).mpr T.isPositive_adjoint_comp_self
  let P : End ℝ E := M.symm (CFC.sqrt G)
  have hP : P.IsPositive := by
    apply (posSemidef_toMatrix_iff b).mp
    change (M (M.symm (CFC.sqrt G))).PosSemidef
    rw [M.apply_symm_apply]
    exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  have hPP : P * P = T.adjoint * T := by
    apply M.injective
    refine (M.map_mul P P).trans ?_
    change M (M.symm (CFC.sqrt G)) * M (M.symm (CFC.sqrt G)) = G
    rw [M.apply_symm_apply, CFC.sqrt_mul_sqrt_self _ hG.nonneg]
  have hnorm (x : E) : ‖P x‖ = ‖T x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← inner_self_eq_norm_sq (𝕜 := ℝ), ← inner_self_eq_norm_sq (𝕜 := ℝ),
      ← LinearMap.adjoint_inner_right, ← LinearMap.adjoint_inner_right T]
    rw [hP.adjoint_eq, show P (P x) = T.adjoint (T x) from LinearMap.congr_fun hPP x]
  obtain ⟨g, hg⟩ := P.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr P.surjective_rangeRestrict)
  have hPg (y : P.range) : P (g y) = y := congrArg Subtype.val (LinearMap.congr_fun hg y)
  let L : P.range →ₗᵢ[ℝ] E :=
    { T.comp g with norm_map' := fun y ↦ (hnorm _).symm.trans (congrArg norm (hPg y)) }
  refine ⟨L.extend.toLinearIsometryEquiv rfl, P, hP, hPP, LinearMap.ext fun x ↦ ?_⟩
  let y := P.rangeRestrict x
  change T x = L.extend (y : E)
  rw [L.extend_apply]
  change T x = T (g y)
  apply sub_eq_zero.mp
  rw [← map_sub, ← norm_eq_zero, ← hnorm, map_sub, hPg]
  simp [y]

end LinearMap
