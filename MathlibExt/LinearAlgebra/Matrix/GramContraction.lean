/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Gram matrices and interpolation by contractions

A Gram matrix records the squared norm of each linear combination of a family. Comparing two
Gram matrices therefore tests both whether an assignment respects linear relations and whether
the induced map increases any norm.

## Main results

* `Matrix.posSemidef_gram_sub_gram_iff_exists_contraction`: the interpolation criterion for two
  finite families, possibly dependent and in different ambient spaces.
-/

public section

open scoped ComplexOrder

namespace Matrix

variable {K ι E F : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]
    [NormedAddCommGroup F] [InnerProductSpace K F]

private theorem gram_sub_nonneg_iff_norm_le [Fintype ι] (u : ι → E) (v : ι → F) :
    (gram K u - gram K v).PosSemidef ↔ ∀ c : ι → K,
      ‖Fintype.linearCombination K v c‖ ≤ ‖Fintype.linearCombination K u c‖ := by
  rw [posSemidef_iff_dotProduct_mulVec, and_iff_right ((isHermitian_gram K u).sub
    (isHermitian_gram K v))]
  simp only [sub_mulVec, dotProduct_sub, star_dotProduct_gram_mulVec, inner_self_eq_norm_sq_to_K,
    sub_nonneg, ← RCLike.ofReal_pow, RCLike.ofReal_le_ofReal, Fintype.linearCombination_apply,
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- **Gram matrix criterion for interpolation by a linear contraction.**
Let $(u_i)$ and $(v_i)$ be two finite families in real or complex inner product spaces over the
same field. There is a continuous linear map of norm at most one taking every $u_i$ to $v_i$ if
and only if their Gram matrices satisfy $G_u-G_v\succeq 0$. The families may be dependent, and
neither ambient space needs to be complete. -/
theorem posSemidef_gram_sub_gram_iff_exists_contraction [Finite ι] (u : ι → E) (v : ι → F) :
    (gram K u - gram K v).PosSemidef ↔ ∃ T : E →L[K] F, ‖T‖ ≤ 1 ∧ ∀ i, T (u i) = v i := by
  classical
  let _ := Fintype.ofFinite ι
  rw [gram_sub_nonneg_iff_norm_le]
  let A := Fintype.linearCombination K u
  let B := Fintype.linearCombination K v
  constructor
  · intro h
    change ∀ c, ‖B c‖ ≤ ‖A c‖ at h
    have hker : A.rangeRestrict.ker ≤ B.ker := by
      intro c hc
      have hAc : A c = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hc)
      exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp (by simpa only [hAc, norm_zero] using
        (h c : ‖B c‖ ≤ ‖A c‖)))
    have hsurj := LinearMap.range_eq_top.mp A.range_rangeRestrict
    let L : A.range →ₗ[K] F := A.rangeRestrict.liftOfSurjective hsurj ⟨B, hker⟩
    have hL (c) : L (A.rangeRestrict c) = B c := LinearMap.equivOfSurjective_apply hsurj hker
    have hb (x : A.range) : ‖L x‖ ≤ 1 * ‖x‖ := by
      obtain ⟨c, rfl⟩ := hsurj x
      rw [hL, one_mul]
      exact h c
    let D := L.mkContinuous 1 hb
    let T := D.comp A.range.orthogonalProjectionOnto
    refine ⟨T, (ContinuousLinearMap.opNorm_comp_le ..).trans ?_, fun i ↦ ?_⟩
    · exact (mul_le_mul (L.mkContinuous_norm_le zero_le_one hb)
        A.range.orthogonalProjectionOnto_norm_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · let c : ι → K := Pi.single i 1
      have hA : A c = u i := by simp [A, c, Fintype.linearCombination_apply_single]
      have hB : B c = v i := by simp [B, c, Fintype.linearCombination_apply_single]
      rw [← hA]
      change L (A.range.orthogonalProjectionOnto ((A.rangeRestrict c : A.range) : E)) = v i
      rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, hL, hB]
  · rintro ⟨T, hT, hTu⟩ c
    have hc : B c = T (A c) := by simp [A, B, Fintype.linearCombination_apply, map_sum, hTu]
    change ‖B c‖ ≤ ‖A c‖
    rw [hc]
    exact (T.le_opNorm _).trans <|
      (mul_le_mul_of_nonneg_right hT (norm_nonneg _)).trans_eq (one_mul _)

end Matrix
