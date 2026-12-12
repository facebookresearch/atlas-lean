/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import MathlibExt.Analysis.Matrix.InverseLogDetDerivative
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Stationary rectangular matrix completions

For a full-row-rank matrix $A$, the derivative of half the log determinant of its row Gram
matrix in direction $H$ is the trace of $A^\dagger H$. Thus the free coordinates of a partial
matrix are stationary precisely when the Moore–Penrose inverse vanishes at the transposed
locations. This is a first-order criterion, not a guarantee of a maximum or minimum.
-/

open Matrix Finset

namespace RectangularSelection

private abbrev Rect (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

private noncomputable abbrev J {m n : ℕ} (A : Rect m n) : ℝ :=
  (1 / 2 : ℝ) * Real.log (A * Aᵀ).det

/- A full-row-rank matrix has invertible row Gram matrix, and its Moore–Penrose inverse
is the right inverse obtained from this Gram matrix. -/
private theorem full_row_gram {m n : ℕ} (A : Rect m n) (hA : A.rank = m) :
    IsUnit (A * Aᵀ) ∧ A.moorePenrose = Aᵀ * (A * Aᵀ)⁻¹ := by
  have hG : IsUnit (A * Aᵀ) := by
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    apply Matrix.mulVec_surjective_iff_rank_eq_card.mpr
    rw [Matrix.rank_self_mul_transpose, hA, Fintype.card_fin]
  let X := Aᵀ * (A * Aᵀ)⁻¹
  have hAX : A * X = 1 := by
    change A * (Aᵀ * (A * Aᵀ)⁻¹) = 1
    rw [← Matrix.mul_assoc]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG)
  have hsymm : ((A * Aᵀ)⁻¹)ᵀ = (A * Aᵀ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  refine ⟨hG, (Matrix.IsMoorePenroseInverse.eq_moorePenrose (X := X) ?_).symm⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hAX, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hAX, Matrix.mul_one]
  · rw [hAX, Matrix.transpose_one]
  · simp only [X, Matrix.transpose_mul, Matrix.transpose_transpose, hsymm, Matrix.mul_assoc]

open scoped Matrix.Norms.Operator in
private theorem hasDerivAt_gram {m n : ℕ} (A H : Rect m n) :
    HasDerivAt (fun t : ℝ ↦ (A + t • H) * (A + t • H)ᵀ) (H * Aᵀ + A * Hᵀ) 0 := by
  have expand (t : ℝ) : (A + t • H) * (A + t • H)ᵀ =
      A * Aᵀ + t • (H * Aᵀ + A * Hᵀ) + (t * t) • (H * Hᵀ) := by
    simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, smul_smul]
    abel
  have ht := hasDerivAt_id' (𝕜 := ℝ) (0 : ℝ)
  simp_rw [expand]
  simpa using! (((hasDerivAt_const (0 : ℝ) (A * Aᵀ)).add
    (ht.smul_const (H * Aᵀ + A * Hᵀ))).add ((ht.mul ht).smul_const (H * Hᵀ)))

/- At an invertible Gram matrix, the directional derivative of `J` is half the log-determinant
velocity. -/
open scoped Matrix.Norms.Operator in
private theorem hasDerivAt_J {m n : ℕ} (A H : Rect m n) (hu : IsUnit (A * Aᵀ)) :
    HasDerivAt (fun t : ℝ ↦ J (A + t • H))
      ((1 / 2 : ℝ) * ((A * Aᵀ)⁻¹ * (H * Aᵀ + A * Hᵀ)).trace) 0 := by
  have h := Matrix.hasDerivAt_logDet_curve (hasDerivAt_gram A H) (by simpa using hu)
  simpa [J] using h.const_mul (1 / 2 : ℝ)

private lemma half_trace {m n : ℕ} (A H : Rect m n)
    (h : A.moorePenrose = Aᵀ * (A * Aᵀ)⁻¹) :
    (1 / 2 : ℝ) * ((A * Aᵀ)⁻¹ * (H * Aᵀ + A * Hᵀ)).trace = (A.moorePenrose * H).trace := by
  let S := (A * Aᵀ)⁻¹
  have hS : Sᵀ = S := by simp [S, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  have h₁ : (S * (H * Aᵀ)).trace = (Aᵀ * S * H).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  have h₂ : (S * (A * Hᵀ)).trace = (Aᵀ * S * H).trace := by
    calc
      _ = ((S * (A * Hᵀ))ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = ((H * Aᵀ) * S).trace := by rw [Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hS]
      _ = (Aᵀ * S * H).trace := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm H]
  rw [h]
  change (1 / 2 : ℝ) * (S * (H * Aᵀ + A * Hᵀ)).trace = (Aᵀ * S * H).trace
  rw [Matrix.mul_add, Matrix.trace_add, h₁, h₂]
  ring

private theorem masked_iff {m n : ℕ} (A : Rect m n) (U : Set (Fin m × Fin n))
    (hj : ∀ H : Rect m n, HasDerivAt (fun t : ℝ ↦ J (A + t • H)) (A.moorePenrose * H).trace 0) :
    (∀ H : Rect m n, (∀ i j, (i, j) ∉ U → H i j = 0) →
      HasDerivAt (fun t : ℝ ↦ J (A + t • H)) 0 0) ↔
      ∀ i j, (i, j) ∈ U → A.moorePenrose j i = 0 := by
  constructor
  · intro hs i j hij
    let H : Rect m n := single i j 1
    have hfree (a : Fin m) (b : Fin n) (h : (a, b) ∉ U) : H a b = 0 := by
      have hne : ¬ (i = a ∧ j = b) := by rintro ⟨rfl, rfl⟩; exact h hij
      simp [H, hne]
    simpa [H, Matrix.trace_mul_single] using (hj H).unique (hs H hfree)
  · intro hzero H hH
    have h : (A.moorePenrose * H).trace = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      change ∑ i, A.moorePenrose j i * H i j = 0
      apply Finset.sum_eq_zero
      intro i _
      by_cases hu : (i, j) ∈ U
      · simp [hzero i j hu]
      · simp [hH i j hu]
    exact h ▸ hj H

end RectangularSelection

open RectangularSelection in
/-- **Directional derivative of rectangular log volume.** Let $A$ be a real matrix of full row
rank. In any direction $H$, the derivative at zero of half the log determinant of the row Gram
matrix of $A+tH$ is $\operatorname{tr}(A^\dagger H)$.

Source: A. Ferrante and M. Pavon, *Matrix Completion à la Dempster by the Principle of
Parsimony*, IEEE Trans. Inform. Theory 57 (2011), no. 6, 3925–3931
([DOI](https://doi.org/10.1109/TIT.2011.2143970)), read in
[arXiv:1006.5385v1, §VI, Lemma 6.4, Eq. (24), p. 10](https://arxiv.org/pdf/1006.5385v1#page=10).
Half the log Gram determinant is the full-row-rank form of their log-volume objective (22).
The empty-row case is included here. -/
public theorem Matrix.hasDerivAt_half_log_det_rowGram {m n : ℕ} (A H : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.rank = m) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log ((A + t • H) * (A + t • H)ᵀ).det)
      (A.moorePenrose * H).trace 0 := by
  obtain ⟨hu, hp⟩ := full_row_gram A hA
  exact (half_trace A H hp) ▸ hasDerivAt_J A H hu

open RectangularSelection in
/-- **Stationarity of a rectangular completion.** Let $A$ be a real matrix of full row rank
and $U$ the unspecified positions. All directional derivatives of half the log Gram determinant
along variations supported on $U$ vanish if and only if $(A^\dagger)_{ji}=0$ at every
$(i,j)\in U$. Stationarity does not assert a local or global extremum.

Source: A. Ferrante and M. Pavon, *Matrix Completion à la Dempster by the Principle of
Parsimony*, IEEE Trans. Inform. Theory 57 (2011), no. 6, 3925–3931
([DOI](https://doi.org/10.1109/TIT.2011.2143970)), read in
[arXiv:1006.5385v1, §VI, Theorem 6.3, pp. 9–11](https://arxiv.org/pdf/1006.5385v1#page=9).
This is the critical-point condition in the proof, using Lemma 6.4. The empty-row case is
included here. -/
public theorem Matrix.stationary_half_log_det_rowGram_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.rank = m) (U : Set (Fin m × Fin n)) :
    (∀ H : Matrix (Fin m) (Fin n) ℝ, (∀ i j, (i, j) ∉ U → H i j = 0) →
      HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log ((A + t • H) * (A + t • H)ᵀ).det) 0 0) ↔
      ∀ i j, (i, j) ∈ U → A.moorePenrose j i = 0 :=
  masked_iff A U (fun H ↦ A.hasDerivAt_half_log_det_rowGram H hA)
