/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Column sums bound the spectrum of a Metzler matrix

A real square matrix `A` is *Metzler* when its off-diagonal entries are nonnegative. Applying
Geršgorin's circle theorem to the transpose `Aᵀ` shows that every complex eigenvalue `μ` of a
Metzler matrix satisfies `Re μ ≤ ∑ i, A i k` for some column `k`. Hence a Metzler matrix whose
column sums are all negative is Hurwitz (`Matrix.IsHurwitz`), and in particular invertible.
Compartmental matrices, whose `k`-th column adds up to minus the rate at which material leaves
the system from compartment `k`, are the main examples.

## Main results

* `MetaMathlibExt.Matrix.exists_re_le_colSum_of_mem_spectrum`: for a Metzler matrix `A`, every
  complex eigenvalue `μ` has `Re μ ≤ ∑ i, A i k` for some `k`.
* `MetaMathlibExt.Matrix.isHurwitz_of_colSum_neg`: a Metzler matrix whose column sums are all
  negative is Hurwitz.
* `MetaMathlibExt.Matrix.mulVec_injective_of_colSum_neg`: such a matrix is injective on vectors.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press (1985),
  Section 6.1 (Geršgorin discs).
* S. Elgart, *A perturbative approach to the analysis of many-compartment models characterized
  by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 3.2, proof of
  Theorem 3.2, where the column form bounds the spectrum of a compartmental matrix.
-/

@[expose] public section

open Matrix

namespace MetaMathlibExt.Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Column sums bound the eigenvalues of a Metzler matrix.** Let `A` be a real square matrix
whose off-diagonal entries are nonnegative (`A i j ≥ 0` for `i ≠ j`). Then for every complex
eigenvalue `μ` of `A` (an element of the spectrum of `A` viewed as a complex matrix) there is an
index `k` with `Re μ ≤ ∑ i, A i k`, the `k`-th column sum of `A`.

Source: Geršgorin's circle theorem (Mathlib's `eigenvalue_mem_ball`) applied to the transpose
`Aᵀ`, which has the same spectrum; R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge
University Press (1985), Section 6.1. -/
theorem exists_re_le_colSum_of_mem_spectrum {A : Matrix ι ι ℝ}
    (hA : ∀ i j, i ≠ j → 0 ≤ A i j) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) : ∃ k, μ.re ≤ ∑ i, A i k := by
  have hμ' : Module.End.HasEigenvalue (Matrix.toLin' (Aᵀ.map (algebraMap ℝ ℂ))) μ := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin', transpose_map,
      spectrum_transpose]
    exact hμ
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hμ'
  refine ⟨k, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hk
  have hre : μ.re - A k k ≤ ‖μ - (Aᵀ.map (algebraMap ℝ ℂ)) k k‖ := by
    have h := Complex.re_le_norm (μ - (Aᵀ.map (algebraMap ℝ ℂ)) k k)
    simpa [Matrix.transpose_apply, Matrix.map_apply] using h
  have hoff : ∑ j ∈ Finset.univ.erase k, ‖(Aᵀ.map (algebraMap ℝ ℂ)) k j‖ =
      ∑ j ∈ Finset.univ.erase k, A j k := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    simp only [Matrix.map_apply, Matrix.transpose_apply, Complex.coe_algebraMap,
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (hA j k hjk)
  have hsum : ∑ i, A i k = A k k + ∑ j ∈ Finset.univ.erase k, A j k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  rw [hsum]
  linarith [hre, hk, hoff.symm.le, hoff.le]

/-- **A Metzler matrix with negative column sums is Hurwitz.** Let `A` be a real square matrix
whose off-diagonal entries are nonnegative and whose column sums `∑ i, A i k` are all negative.
Then every complex eigenvalue of `A` has negative real part.

Source: `exists_re_le_colSum_of_mem_spectrum`; the column form of Geršgorin's theorem (R. A. Horn
and C. R. Johnson, *Matrix Analysis*, Cambridge University Press (1985), Section 6.1), as used by
S. Elgart, arXiv:2109.05605v2 (2021), Section 3.2, proof of Theorem 3.2. -/
theorem isHurwitz_of_colSum_neg {A : Matrix ι ι ℝ} (hA : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hcol : ∀ k, ∑ i, A i k < 0) : A.IsHurwitz := by
  intro μ hμ
  obtain ⟨k, hk⟩ := exists_re_le_colSum_of_mem_spectrum hA hμ
  exact hk.trans_lt (hcol k)

omit [DecidableEq ι] in
/-- **A Metzler matrix with negative column sums is injective.** Let `A` be a real square matrix
whose off-diagonal entries are nonnegative and whose column sums are all negative. Then
`v ↦ A v` is injective: `A v = A w` implies `v = w`.

Source: `isHurwitz_of_colSum_neg`, since `0` is then not an eigenvalue of `A`; compare the
invertibility of the disease-free system matrix in S. Elgart, arXiv:2109.05605v2 (2021),
Section 3.2, after Eq. (3.4). -/
theorem mulVec_injective_of_colSum_neg {A : Matrix ι ι ℝ} (hA : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hcol : ∀ k, ∑ i, A i k < 0) : Function.Injective A.mulVec := by
  classical
  have hH := isHurwitz_of_colSum_neg hA hcol
  rw [Matrix.mulVec_injective_iff_isUnit]
  by_contra hnot
  have h0 : (0 : ℂ) ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
    rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff]
    intro hu
    apply hnot
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hu ⊢
    have hdet : (A.map (algebraMap ℝ ℂ)).det = algebraMap ℝ ℂ A.det :=
      (RingHom.map_det (algebraMap ℝ ℂ) A).symm
    rw [hdet] at hu
    exact (map_ne_zero (algebraMap ℝ ℂ)).1 hu
  exact lt_irrefl _ (hH 0 h0)

end MetaMathlibExt.Matrix
