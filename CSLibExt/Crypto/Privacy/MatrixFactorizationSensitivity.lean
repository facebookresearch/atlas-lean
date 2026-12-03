/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed

/-!
# Sensitivity of a matrix factorization

Changing a single data row changes the measured matrix by the outer product of the corresponding
column of the factor and the row difference. Its Frobenius norm is the product of their Euclidean
norms. This gives a sensitivity bound for a rectangular real factor without a bound on the
unchanged data. The bound concerns the deterministic query, not the privacy of a noise mechanism.

ATLAS article: `af_df1015bd53184b9bbc0fe344`.

## References

* Choquette-Choo, McMahan, Rush and Thakurta, *Multi-Epoch Matrix Factorization Mechanisms for
  Private Machine Learning*, arXiv:2211.06530v2, Appendix H.1, Theorem H.1, condition 1 with
  one participation, Eq. (10), pp. 26–27 (the normalized one-column case).
* Denisov, McMahan, Rush, Smith and Thakurta, *Improved Differential Privacy for SGD via Optimal
  Private Linear Operators on Adaptive Streams*, arXiv:2202.08312v3, Definition 3.1 and Theorem
  3.1, p. 5, and Appendix E.1, p. 20 (the single-row argument for a square factor).
-/

public section

open scoped Matrix.Norms.Frobenius

namespace Cslib.Crypto.Privacy

/-- Single-row adjacency for real data matrices: all rows except a witness row agree, and its
Euclidean change is at most `ζ` (Denisov et al., arXiv:2202.08312v3, Definition 3.1, p. 5).
The witness row need not actually change. -/
@[expose] def rowL2Adj {n d : ℕ} (ζ : ℝ) (G H : Matrix (Fin n) (Fin d) ℝ) : Prop :=
  ∃ i, (∀ j, j ≠ i → G j = H j) ∧ ‖WithLp.toLp 2 (G i - H i)‖ ≤ ζ

/-- The largest Euclidean norm among the columns of a real matrix with at least one column;
this is `γ` in Denisov et al., arXiv:2202.08312v3, Theorem 3.1, p. 5. -/
@[expose] noncomputable def maxColumnL2Norm {k n : ℕ} [NeZero n]
    (C : Matrix (Fin k) (Fin n) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖WithLp.toLp 2 (C.col j)‖

private theorem measured_change_eq_outer {k n d : ℕ} (C : Matrix (Fin k) (Fin n) ℝ)
    {G H : Matrix (Fin n) (Fin d) ℝ} {i : Fin n} (hoff : ∀ j, j ≠ i → G j = H j) :
    C * G - C * H = Matrix.vecMulVec (C.col i) (G i - H i) := by
  rw [← Matrix.mul_sub]
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rfl
  · intro j _ hji
    simp [Matrix.sub_apply, hoff j hji]
  · simp

private theorem frobenius_norm_outer {k d : ℕ} (u : Fin k → ℝ) (v : Fin d → ℝ) :
    ‖Matrix.vecMulVec u v‖ = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  simp only [Matrix.frobenius_norm_def, Matrix.vecMulVec_apply, norm_mul, Real.rpow_two,
    mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, ← Real.sqrt_eq_rpow, PiLp.norm_eq_of_L2]
  exact Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _

/-- **Single-row sensitivity of a matrix factorization.** For positive `k, n, d` and `ζ ≥ 0`,
if two `n × d` data matrices agree off one row and its Euclidean change is at most `ζ`, the
Frobenius norm of the change measured by a real `k × n` factor `C` is at most the largest
Euclidean column norm of `C` times `ζ`. This includes equal data matrices and zero bounds.
This rectangular form follows by the outer-product argument of Denisov et al.,
arXiv:2202.08312v3, Appendix E.1, p. 20; compare Choquette-Choo et al., arXiv:2211.06530v2,
Theorem H.1, Eq. (10), pp. 26–27, for one participation. -/
theorem row_adjacent_frobenius_le_max_column_norm {k n d : ℕ} [NeZero k] [NeZero n] [NeZero d]
    (C : Matrix (Fin k) (Fin n) ℝ) {G H : Matrix (Fin n) (Fin d) ℝ} {ζ : ℝ}
    (hζ : 0 ≤ ζ) (hadj : rowL2Adj ζ G H) : ‖C * G - C * H‖ ≤ maxColumnL2Norm C * ζ := by
  obtain ⟨i, hoff, hrow⟩ := hadj
  rw [measured_change_eq_outer C hoff, frobenius_norm_outer]
  calc
    _ ≤ ‖WithLp.toLp 2 (C.col i)‖ * ζ := mul_le_mul_of_nonneg_left hrow (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Finset.le_sup' (fun j ↦ ‖WithLp.toLp 2 (C.col j)‖) (Finset.mem_univ i)) hζ

end Cslib.Crypto.Privacy
