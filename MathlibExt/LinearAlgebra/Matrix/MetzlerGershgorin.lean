/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Row and column sums bound the eigenvalues of a Metzler matrix

A real square matrix is *Metzler* when its off-diagonal entries are nonnegative. For such a
matrix `A`, Gershgorin's circle theorem places every complex eigenvalue `μ` in a disc centred at
a diagonal entry `A i i` of radius `∑_{j ≠ i} A i j`, so `Re μ ≤ ∑ j, A i j`: the real part of an
eigenvalue is at most some row sum. Applied to the transpose, which has the same eigenvalues,
it is also at most some column sum. In particular a Metzler matrix all of whose row sums, or all
of whose column sums, are negative is Hurwitz (`Matrix.IsHurwitz`). Linearized compartmental
models produce such matrices: when every compartment loses mass at a positive rate, each column
of the transfer matrix sums to minus that loss rate.

## Main results

* `Matrix.exists_re_le_sum_row_of_mem_spectrum`: for a Metzler matrix `A`, every complex
  eigenvalue `μ` has `Re μ ≤ ∑ j, A i j` for some `i`.
* `Matrix.exists_re_le_sum_col_of_mem_spectrum`: likewise `Re μ ≤ ∑ i, A i j` for some `j`.
* `Matrix.isHurwitz_of_sum_row_neg`, `Matrix.isHurwitz_of_sum_col_neg`: a Metzler matrix whose
  row sums, or whose column sums, are all negative is Hurwitz.

## References

* S. Gerschgorin, *Über die Abgrenzung der Eigenwerte einer Matrix*, Izv. Akad. Nauk SSSR,
  Ser. Fiz.-Mat. 6 (1931), 749–754.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  §6.1, Theorem 6.1.1.
-/

@[expose] public section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Row-sum bound for the eigenvalues of a Metzler matrix.** Let `A` be a real square matrix
over a finite index type whose off-diagonal entries are nonnegative (`0 ≤ A i j` whenever
`i ≠ j`). Then every complex eigenvalue `μ` of `A` (an element of the spectrum of `A` viewed as
a complex matrix) satisfies `Re μ ≤ ∑ j, A i j` for some row index `i`.

Source: S. Gerschgorin, Izv. Akad. Nauk SSSR, Ser. Fiz.-Mat. 6 (1931), 749–754, the circle
theorem; R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed. (2013), §6.1,
Theorem 6.1.1. -/
theorem exists_re_le_sum_row_of_mem_spectrum {A : Matrix ι ι ℝ}
    (hA : ∀ i j, i ≠ j → 0 ≤ A i j) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) : ∃ i, μ.re ≤ ∑ j, A i j := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hμ
  refine ⟨i, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hi
  have hsum : ∑ j ∈ Finset.univ.erase i, ‖(A.map (algebraMap ℝ ℂ)) i j‖ =
      ∑ j ∈ Finset.univ.erase i, A i j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_erase] at hj
    simp [Complex.norm_real, abs_of_nonneg (hA i j (Ne.symm hj.1))]
  have hre : μ.re - A i i ≤ ‖μ - (A.map (algebraMap ℝ ℂ)) i i‖ := by
    simpa using Complex.re_le_norm (μ - (A.map (algebraMap ℝ ℂ)) i i)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  linarith

/-- **Column-sum bound for the eigenvalues of a Metzler matrix.** Let `A` be a real square
matrix over a finite index type whose off-diagonal entries are nonnegative (`0 ≤ A i j`
whenever `i ≠ j`). Then every complex eigenvalue `μ` of `A` satisfies `Re μ ≤ ∑ i, A i j` for
some column index `j`.

Source: S. Gerschgorin, Izv. Akad. Nauk SSSR, Ser. Fiz.-Mat. 6 (1931), 749–754, the circle
theorem applied to the transpose; R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed.
(2013), §6.1, Theorem 6.1.1. -/
theorem exists_re_le_sum_col_of_mem_spectrum {A : Matrix ι ι ℝ}
    (hA : ∀ i j, i ≠ j → 0 ≤ A i j) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) : ∃ j, μ.re ≤ ∑ i, A i j := by
  have hμ' : μ ∈ spectrum ℂ (Aᵀ.map (algebraMap ℝ ℂ)) := by
    rwa [transpose_map, spectrum_transpose]
  simpa [transpose_apply] using
    exists_re_le_sum_row_of_mem_spectrum (A := Aᵀ) (fun i j h => hA j i (Ne.symm h)) hμ'

/-- **A Metzler matrix with negative row sums is Hurwitz.** Let `A` be a real square matrix over
a finite index type whose off-diagonal entries are nonnegative (`0 ≤ A i j` whenever `i ≠ j`)
and whose row sums are all negative (`∑ j, A i j < 0` for every `i`). Then every complex
eigenvalue of `A` has negative real part.

Source: S. Gerschgorin, Izv. Akad. Nauk SSSR, Ser. Fiz.-Mat. 6 (1931), 749–754, the circle
theorem; R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed. (2013), §6.1,
Theorem 6.1.1. -/
theorem isHurwitz_of_sum_row_neg {A : Matrix ι ι ℝ} (hA : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hsum : ∀ i, ∑ j, A i j < 0) : A.IsHurwitz := fun μ hμ => by
  obtain ⟨i, hi⟩ := exists_re_le_sum_row_of_mem_spectrum hA hμ
  exact hi.trans_lt (hsum i)

/-- **A Metzler matrix with negative column sums is Hurwitz.** Let `A` be a real square matrix
over a finite index type whose off-diagonal entries are nonnegative (`0 ≤ A i j` whenever
`i ≠ j`) and whose column sums are all negative (`∑ i, A i j < 0` for every `j`). Then every
complex eigenvalue of `A` has negative real part.

Source: S. Gerschgorin, Izv. Akad. Nauk SSSR, Ser. Fiz.-Mat. 6 (1931), 749–754, the circle
theorem applied to the transpose; R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed.
(2013), §6.1, Theorem 6.1.1. -/
theorem isHurwitz_of_sum_col_neg {A : Matrix ι ι ℝ} (hA : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hsum : ∀ j, ∑ i, A i j < 0) : A.IsHurwitz := fun μ hμ => by
  obtain ⟨j, hj⟩ := exists_re_le_sum_col_of_mem_spectrum hA hμ
  exact hj.trans_lt (hsum j)

end Matrix
