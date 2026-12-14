/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# The positive normalization of a Gram–Schmidt frame

Matching all the successive spans leaves a phase choice at each position of an orthonormal
frame. Requiring the diagonal coefficients to be positive real numbers fixes those phases.

## Main results

* `InnerProductSpace.eq_gramSchmidtNormed_iff`: characterize the normalized Gram–Schmidt frame
  by its orthonormality, its successive spans, and its positive diagonal coefficients.
-/

public section

open Submodule

namespace InnerProductSpace

variable {K E : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E] {m : ℕ}

private theorem gramSchmidt_eq_smul_of_same_flag (v w : Fin m → E) (hw : Orthonormal K w)
    (hf : ∀ i, span K (w '' Set.Iic i) = span K (v '' Set.Iic i)) (i : Fin m) :
    gramSchmidt K v i = inner K (w i) (v i) • w i := by
  let g := gramSchmidt K v
  let P := span K (w '' Set.Iio i)
  have hP : P = span K (v '' Set.Iio i) := by
    apply span_eq_span
    · rintro _ ⟨j, hj, rfl⟩
      apply span_mono (Set.image_mono (Set.Iic_subset_Iio.mpr hj) : v '' Set.Iic j ⊆ _)
      rw [← hf j]
      exact subset_span ⟨j, Set.mem_Iic.mpr le_rfl, rfl⟩
    · rintro _ ⟨j, hj, rfl⟩
      apply span_mono (Set.image_mono (Set.Iic_subset_Iio.mpr hj) : w '' Set.Iic j ⊆ _)
      rw [hf j]
      exact subset_span ⟨j, Set.mem_Iic.mpr le_rfl, rfl⟩
  have hwP : P ≤ (innerₛₗ K (w i)).ker := by
    apply span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact hw.2 (ne_of_gt hj)
  have hgP : P ≤ (innerₛₗ K (g i)).ker := by
    rw [hP]
    apply span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact gramSchmidt_inv_triangular K v hj
  have hrem : v i - g i ∈ P := by
    rw [hP, ← span_gramSchmidt_Iio K v i]
    have h := gramSchmidt_def'' K v i
    rw [sub_eq_iff_eq_add.mpr (h.trans (add_comm _ _))]
    exact sum_mem fun j hj ↦ smul_mem _ _ (subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
  have hgi : g i ∈ span K (w '' Set.Iic i) := by
    rw [hf i]
    exact gramSchmidt_mem_span K v le_rfl
  rw [← Set.insert_Iio, Set.image_insert_eq, mem_span_insert] at hgi
  obtain ⟨c, z, hz, hdecomp⟩ := hgi
  have hz₀ : z = 0 := by
    have h₁ : inner K (w i) z = 0 := hwP hz
    have h₂ : inner K (g i) z = 0 := hgP hz
    apply (inner_self_eq_zero (𝕜 := K)).mp
    simpa [hdecomp, inner_add_left, inner_smul_left, h₁] using h₂
  rw [hz₀, add_zero] at hdecomp
  have hcoeff : inner K (w i) (v i) = c := by
    have h : inner K (w i) (v i - g i) = 0 := hwP hrem
    simpa only [inner_sub_right, hdecomp, inner_smul_right,
      inner_self_eq_one_of_norm_eq_one (𝕜 := K) (hw.norm_eq_one i), mul_one, sub_eq_zero] using h
  rw [hcoeff]
  exact hdecomp

/-- **The normalized Gram–Schmidt frame is uniquely determined.** Let $v_1,\ldots,v_m$ be
linearly independent vectors in a real or complex inner product space. A list $w_1,\ldots,w_m$
is the normalized Gram–Schmidt list of $v$ if and only if it is orthonormal, every prefix of $w$
spans the same subspace as the corresponding prefix of $v$, and the coefficient of $w_i$ in
$v_i$ is a positive real number for every $i$.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§6B, Exercises 9–10, p. 208](https://linear.axler.net/LADR4e.pdf#page=222), for the process in
[6.32, p. 201](https://linear.axler.net/LADR4e.pdf#page=215). -/
theorem eq_gramSchmidtNormed_iff (v w : Fin m → E) (hv : LinearIndependent K v) :
    w = gramSchmidtNormed K v ↔ Orthonormal K w ∧
      (∀ i, span K (w '' Set.Iic i) = span K (v '' Set.Iic i)) ∧
      ∀ i, ∃ r : ℝ, 0 < r ∧ inner K (w i) (v i) = (r : K) := by
  constructor
  · rintro rfl
    have hw := gramSchmidtNormed_orthonormal hv
    have hf (i : Fin m) := (span_gramSchmidtNormed v (Set.Iic i)).trans (span_gramSchmidt_Iic K v i)
    refine ⟨hw, hf, fun i ↦ ?_⟩
    let g := gramSchmidt K v i
    have hg : g ≠ 0 := gramSchmidt_ne_zero i hv
    have hnorm : (‖g‖ : K) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hg)
    refine ⟨‖g‖, norm_pos_iff.mpr hg, ?_⟩
    apply smul_left_injective K (hw.ne_zero i)
    dsimp only
    rw [← gramSchmidt_eq_smul_of_same_flag v _ hw hf i, gramSchmidtNormed]
    exact (smul_inv_smul₀ hnorm g).symm
  · rintro ⟨hw, hf, hd⟩
    funext i
    obtain ⟨r, hr, hcoef⟩ := hd i
    have hg := gramSchmidt_eq_smul_of_same_flag v w hw hf i
    rw [hcoef] at hg
    rw [gramSchmidtNormed, hg, norm_smul, hw.norm_eq_one, mul_one, RCLike.norm_ofReal,
      abs_of_pos hr, inv_smul_smul₀ (RCLike.ofReal_ne_zero.mpr hr.ne')]

end InnerProductSpace
