/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank
public import MathlibExt.LinearAlgebra.Matrix.Factorizations.Polar
import Mathlib.Tactic.Ring

/-!
# Frobenius approximation by semi-orthogonal matrices

For a rectangular real matrix, the two possible semi-orthogonality equations describe
orthonormal rows or orthonormal columns. Expanding the squared Frobenius distance reduces
its minimization on this set to maximizing the trace pairing with the given matrix.

## References

* Jeremy Bernstein and Laker Newhouse, *Old Optimizer, New Norm: An Anthology*,
  arXiv:2409.20325v2, Proposition 4 and Appendix B, equations (44)–(47).
-/

open scoped BigOperators Matrix.Norms.Frobenius

namespace Matrix

public section

variable {m n : ℕ}

/-- A real rectangular matrix is semi-orthogonal if its rows or its columns are orthonormal. -/
def IsSemiOrthogonal (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  A * Aᵀ = 1 ∨ Aᵀ * A = 1

/-- A semi-orthogonal matrix has a left or right transpose inverse. -/
theorem isSemiOrthogonal_iff (A : Matrix (Fin m) (Fin n) ℝ) :
    A.IsSemiOrthogonal ↔ A * Aᵀ = 1 ∨ Aᵀ * A = 1 := by
  simp only [IsSemiOrthogonal]

private theorem trace_transpose_mul_eq_sum (A B : Matrix (Fin m) (Fin n) ℝ) :
    trace (Aᵀ * B) = ∑ i, ∑ j, A i j * B i j := by
  change (∑ j : Fin n, (Aᵀ * B) j j) = _
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- The squared Frobenius norm is the trace of the real column Gram matrix.

Derived here by summing the diagonal entries of the Gram matrix.

Source: [J. Bernstein and L. Newhouse, *Old Optimizer, New Norm*
(Appendix B, (44)–(47))][bernstein2024oldOptimizer]. -/
theorem frobenius_sq_eq_trace (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ (2 : ℕ) = trace (Aᵀ * A) := by
  have hnonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Real.rpow_nonneg (norm_nonneg (A i j)) _
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnonneg,
    trace_transpose_mul_eq_sum]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  simp only [pow_two]

/-- The squared Frobenius norm of a semi-orthogonal `m × n` real matrix is `min m n`. -/
theorem IsSemiOrthogonal.frobenius_sq_eq_min {A : Matrix (Fin m) (Fin n) ℝ}
    (h : A.IsSemiOrthogonal) : ‖A‖ ^ (2 : ℕ) = ((min m n : ℕ) : ℝ) := by
  rw [frobenius_sq_eq_trace]
  rcases h with hr | hc
  · have hcap := (rank_mul_le_left A Aᵀ).trans A.rank_le_card_width
    rw [hr, rank_one, Fintype.card_fin, Fintype.card_fin] at hcap
    rw [trace_mul_comm, hr, trace_one, Fintype.card_fin, Nat.min_eq_left hcap]
  · have hcap := (rank_mul_le_left Aᵀ A).trans Aᵀ.rank_le_card_width
    rw [hc, rank_one, Fintype.card_fin, Fintype.card_fin] at hcap
    rw [hc, trace_one, Fintype.card_fin, Nat.min_eq_right hcap]

/-- Every entry of a semi-orthogonal real matrix lies between `-1` and `1`. -/
theorem IsSemiOrthogonal.abs_apply_le_one {A : Matrix (Fin m) (Fin n) ℝ}
    (h : A.IsSemiOrthogonal) (i : Fin m) (j : Fin n) : |A i j| ≤ 1 := by
  rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]
  rcases h with hr | hc
  · have hsum : ∑ l, (A i l) ^ (2 : ℕ) = 1 := by
      calc
        _ = (A * Aᵀ) i i := by simp only [Matrix.mul_apply, transpose_apply, pow_two]
        _ = 1 := by rw [hr, one_apply_eq]
    rw [← hsum]
    exact Finset.single_le_sum (fun l _ => sq_nonneg (A i l)) (Finset.mem_univ j)
  · have hsum : ∑ l, (A l j) ^ (2 : ℕ) = 1 := by
      calc
        _ = (Aᵀ * A) j j := by simp only [Matrix.mul_apply, transpose_apply, pow_two]
        _ = 1 := by rw [hc, one_apply_eq]
    rw [← hsum]
    exact Finset.single_le_sum (fun l _ => sq_nonneg (A l j)) (Finset.mem_univ i)

/-- The squared Frobenius distance from a semi-orthogonal real matrix `A` to `G`
is `min m n - 2 * trace (Aᵀ * G) + ‖G‖²` for `m` rows and `n` columns. -/
theorem IsSemiOrthogonal.frobenius_sub_sq {A : Matrix (Fin m) (Fin n) ℝ}
    (h : A.IsSemiOrthogonal) (G : Matrix (Fin m) (Fin n) ℝ) :
    ‖A - G‖ ^ (2 : ℕ) = ((min m n : ℕ) : ℝ) - 2 * trace (Aᵀ * G) + ‖G‖ ^ (2 : ℕ) := by
  have hsym : trace (Gᵀ * A) = trace (Aᵀ * G) := by
    rw [trace_transpose_mul_eq_sum, trace_transpose_mul_eq_sum]
    simp only [mul_comm]
  calc
    ‖A - G‖ ^ (2 : ℕ) = trace ((A - G)ᵀ * (A - G)) := frobenius_sq_eq_trace _
    _ = trace (Aᵀ * A) - 2 * trace (Aᵀ * G) + trace (Gᵀ * G) := by
      simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub, hsym]
      ring
    _ = _ := by rw [← frobenius_sq_eq_trace A, ← frobenius_sq_eq_trace G, h.frobenius_sq_eq_min]

private theorem semiOrthogonal_mul_orthogonal {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsSemiOrthogonal) {U : Matrix (Fin m) (Fin m) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ orthogonalGroup (Fin m) ℝ)
    (hV : V ∈ orthogonalGroup (Fin n) ℝ) : (U * A * Vᵀ).IsSemiOrthogonal := by
  have hUU : U * Uᵀ = 1 := (mem_orthogonalGroup_iff (Fin m) ℝ).mp hU
  have hUtU : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hVV : V * Vᵀ = 1 := (mem_orthogonalGroup_iff (Fin n) ℝ).mp hV
  have hVtV : Vᵀ * V = 1 := (mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  rcases hA with hr | hc
  · apply Or.inl
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᵀ V, hVtV, Matrix.one_mul,
      ← Matrix.mul_assoc A Aᵀ, hr, Matrix.one_mul, hUU]
  · apply Or.inr
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul,
      ← Matrix.mul_assoc Aᵀ A, hc, Matrix.one_mul, hVV]

private theorem trace_pairing_mul_orthogonal (A G : Matrix (Fin m) (Fin n) ℝ)
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ orthogonalGroup (Fin m) ℝ) (hV : V ∈ orthogonalGroup (Fin n) ℝ) :
    trace ((U * A * Vᵀ)ᵀ * (U * G * Vᵀ)) = trace (Aᵀ * G) := by
  have hUtU : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hVtV : Vᵀ * V = 1 := (mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul,
    ← Matrix.mul_assoc Aᵀ G, trace_mul_cycle', ← Matrix.mul_assoc Vᵀ V, hVtV, Matrix.one_mul]

private def rectDiagonal (m : ℕ) (d : Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  of fun i j => if i.val = j.val then d j else 0

private theorem trace_pairing_rectDiagonal (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ) :
    trace (Aᵀ * rectDiagonal m d) =
      ∑ j : Fin n, if hj : j.val < m then A ⟨j.val, hj⟩ j * d j else 0 := by
  classical
  change (∑ j : Fin n, (Aᵀ * rectDiagonal m d) j j) = _
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_apply]
  by_cases hj : j.val < m
  · rw [dite_eq_left hj, Finset.sum_eq_single (⟨j.val, hj⟩ : Fin m)]
    · simp [Matrix.transpose_apply, rectDiagonal]
    · intro i _ hi
      have hv : i.val ≠ j.val := fun h => hi (Fin.ext h)
      simp [rectDiagonal, hv]
    · simp
  · rw [dite_eq_right hj]
    apply Finset.sum_eq_zero
    intro i _
    have hv : i.val ≠ j.val := fun h => hj (h ▸ i.isLt)
    simp [rectDiagonal, hv]

private theorem trace_pairing_rectDiagonal_le {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsSemiOrthogonal) (d : Fin n → ℝ) (hd : ∀ j, 0 ≤ d j) :
    trace (Aᵀ * rectDiagonal m d) ≤ ∑ j, d j := by
  rw [trace_pairing_rectDiagonal]
  apply Finset.sum_le_sum
  intro j _
  split_ifs with hj
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (hA.abs_apply_le_one ⟨j.val, hj⟩ j)) (hd j)
  · exact hd j

private theorem rectDiagonal_gram (d : Fin n → ℝ) :
    (rectDiagonal m d)ᵀ * rectDiagonal m d =
      diagonal (fun j => if j.val < m then d j ^ (2 : ℕ) else 0) := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, rectDiagonal, of_apply, diagonal_apply]
  by_cases hij : i = j
  · subst j
    by_cases hi : i.val < m
    · rw [ite_eq_left hi, ite_eq_left rfl, Finset.sum_eq_single (⟨i.val, hi⟩ : Fin m)]
      · simp [pow_two]
      · intro l _ hl
        have hne : l.val ≠ i.val := fun h => hl (Fin.ext h)
        simp [hne]
      · simp
    · simp [hi, show ∀ l : Fin m, l.val ≠ i.val from fun l h => hi (h ▸ l.isLt)]
  · rw [ite_eq_right hij]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : l.val = i.val
    · simp [hl, Fin.val_ne_of_ne hij]
    · simp [hl]

private theorem rectDiagonal_mul_transpose (d : Fin n → ℝ) :
    rectDiagonal m d * (rectDiagonal m d)ᵀ =
      diagonal (fun i => if h : i.val < n then d ⟨i.val, h⟩ ^ (2 : ℕ) else 0) := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, rectDiagonal, of_apply, diagonal_apply]
  by_cases hij : i = j
  · subst j
    by_cases hi : i.val < n
    · rw [ite_eq_left rfl, dite_eq_left hi, Finset.sum_eq_single (⟨i.val, hi⟩ : Fin n)]
      · simp [pow_two]
      · intro l _ hl
        have hne : i.val ≠ l.val := fun h => hl (Fin.ext h.symm)
        simp [hne]
      · simp
    · rw [ite_eq_left rfl, dite_eq_right hi]
      apply Finset.sum_eq_zero
      intro l _
      have hne : i.val ≠ l.val := fun h => hi (h.symm ▸ l.isLt)
      simp [hne]
  · rw [ite_eq_right hij]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : i.val = l.val
    · have hl' : j.val ≠ l.val := fun h => hij (Fin.ext (hl.trans h.symm))
      simp [hl, hl']
    · simp [hl]

private theorem rectDiagonal_semiOrthogonal (d : Fin n → ℝ)
    (h : ∀ j, j.val < m → d j ^ (2 : ℕ) = 1) : (rectDiagonal m d).IsSemiOrthogonal := by
  rcases le_total m n with hmn | hnm
  · apply Or.inl
    rw [rectDiagonal_mul_transpose, ← diagonal_one]
    congr 1
    funext i
    have hi := i.isLt.trans_le hmn
    rw [dite_eq_left hi, h ⟨i.val, hi⟩ i.isLt]
  · apply Or.inr
    rw [rectDiagonal_gram, ← diagonal_one]
    congr 1
    funext j
    have hj := j.isLt.trans_le hnm
    rw [ite_eq_left hj, h j hj]

/-- If `d` vanishes at every index `j` with `m ≤ j`, and `A ⟨j, _⟩ j = 1` for every `j < m`
with `d j ≠ 0`, then the trace pairing of `A` with `rectDiagonal m d` is `∑ j, d j`. -/
private theorem trace_pairing_rectDiagonal_eq_sum (A : Matrix (Fin m) (Fin n) ℝ)
    (d : Fin n → ℝ) (hz : ∀ j, m ≤ j.val → d j = 0)
    (h : ∀ j (hj : j.val < m), d j ≠ 0 → A ⟨j.val, hj⟩ j = 1) :
    trace (Aᵀ * rectDiagonal m d) = ∑ j, d j := by
  rw [trace_pairing_rectDiagonal]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · simpa only [mul_left_eq_self₀, Classical.or_iff_not_imp_right] using h j hj
  · rw [hz j (Nat.le_of_not_gt hj)]

private theorem trace_pairing_rectDiagonal_eq (d e : Fin n → ℝ)
    (hz : ∀ j, m ≤ j.val → d j = 0) (h : ∀ j, d j ≠ 0 → e j = 1) :
    trace ((rectDiagonal m e)ᵀ * rectDiagonal m d) = ∑ j, d j :=
  trace_pairing_rectDiagonal_eq_sum _ d hz fun j _ hd => by simp [rectDiagonal, h j hd]

private theorem orthogonal_transpose {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ}
    (hU : U ∈ orthogonalGroup (Fin k) ℝ) : Uᵀ ∈ orthogonalGroup (Fin k) ℝ := by
  exact (mem_orthogonalGroup_iff (Fin k) ℝ).mpr
    (by simpa only [transpose_transpose] using (mem_orthogonalGroup_iff' (Fin k) ℝ).mp hU)

private theorem undo_orthogonal_coordinates (A : Matrix (Fin m) (Fin n) ℝ)
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ orthogonalGroup (Fin m) ℝ) (hV : V ∈ orthogonalGroup (Fin n) ℝ) :
    U * (Uᵀ * A * V) * Vᵀ = A := by
  have hUU := (mem_orthogonalGroup_iff (Fin m) ℝ).mp hU
  have hVV := (mem_orthogonalGroup_iff (Fin n) ℝ).mp hV
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᵀ, hUU, Matrix.one_mul, hVV, Matrix.mul_one]

private theorem trace_pairing_le_of_svd {A G : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsSemiOrthogonal) {U : Matrix (Fin m) (Fin m) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hU : U ∈ orthogonalGroup (Fin m) ℝ) (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    (hd : ∀ j, 0 ≤ d j) (hG : G = U * rectDiagonal m d * Vᵀ) :
    trace (Aᵀ * G) ≤ ∑ j, d j := by
  let X := Uᵀ * A * V
  have hX : X.IsSemiOrthogonal := by
    simpa only [X, transpose_transpose] using
      semiOrthogonal_mul_orthogonal hA (orthogonal_transpose hU) (orthogonal_transpose hV)
  rw [hG, ← undo_orthogonal_coordinates A hU hV, trace_pairing_mul_orthogonal _ _ hU hV]
  exact trace_pairing_rectDiagonal_le hX d hd

/-- A nearest semi-orthogonal matrix minimizes the Frobenius distance among matrices with
orthonormal rows or columns. -/
def IsNearestSemiOrthogonal (G A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  A.IsSemiOrthogonal ∧ ∀ B, B.IsSemiOrthogonal → ‖A - G‖ ≤ ‖B - G‖

/-- A nearest semi-orthogonal matrix is feasible and has no larger Frobenius distance than
any other feasible matrix. -/
theorem isNearestSemiOrthogonal_iff (G A : Matrix (Fin m) (Fin n) ℝ) :
    G.IsNearestSemiOrthogonal A ↔
      A.IsSemiOrthogonal ∧ ∀ B, B.IsSemiOrthogonal → ‖A - G‖ ≤ ‖B - G‖ := by
  simp only [IsNearestSemiOrthogonal]

/-- For semi-orthogonal `A` and `B`, `A` is at least as close to `G` as `B` in Frobenius norm
exactly when the trace pairing of `A` with `G` is at least that of `B`. -/
private theorem norm_sub_le_iff_trace_pairing_le {A B : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsSemiOrthogonal) (hB : B.IsSemiOrthogonal) (G : Matrix (Fin m) (Fin n) ℝ) :
    ‖A - G‖ ≤ ‖B - G‖ ↔ trace (Bᵀ * G) ≤ trace (Aᵀ * G) := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hA.frobenius_sub_sq, hB.frobenius_sub_sq]
  constructor <;> intro h <;> linarith

private theorem isNearest_of_svd_signs {G : Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hU : U ∈ orthogonalGroup (Fin m) ℝ) (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    (hd : ∀ j, 0 ≤ d j) (hz : ∀ j, m ≤ j.val → d j = 0)
    (hG : G = U * rectDiagonal m d * Vᵀ) (e : Fin n → ℝ)
    (hsq : ∀ j, j.val < m → e j ^ (2 : ℕ) = 1) (he : ∀ j, d j ≠ 0 → e j = 1) :
    G.IsNearestSemiOrthogonal (U * rectDiagonal m e * Vᵀ) := by
  let A := U * rectDiagonal m e * Vᵀ
  have hA : A.IsSemiOrthogonal := semiOrthogonal_mul_orthogonal
    (rectDiagonal_semiOrthogonal e hsq) hU hV
  have hmax : trace (Aᵀ * G) = ∑ j, d j := by
    rw [hG, trace_pairing_mul_orthogonal _ _ hU hV, trace_pairing_rectDiagonal_eq d e hz he]
  refine ⟨hA, fun B hB => (norm_sub_le_iff_trace_pairing_le hA hB G).mpr ?_⟩
  simpa only [hmax] using trace_pairing_le_of_svd hB hU hV hd hG

/-- For a real rectangular matrix `G = U Σ Vᵀ` with orthogonal factors and nonnegative
rectangular diagonal `Σ` given by `d`, the trace pairing of any semi-orthogonal `A` with `G`
is at most the sum of the diagonal weights, including any zero padding. -/
theorem trace_pairing_le_sum_of_svd {A G : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsSemiOrthogonal) {U : Matrix (Fin m) (Fin m) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hU : U ∈ orthogonalGroup (Fin m) ℝ) (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    (hd : ∀ j, 0 ≤ d j)
    (hG : G = U * (of fun i j => if i.val = j.val then d j else 0) * Vᵀ) :
    trace (Aᵀ * G) ≤ ∑ j, d j :=
  trace_pairing_le_of_svd hA hU hV hd hG

/-- In a real rectangular SVD with orthogonal factors and nonnegative singular values, the
thin product, obtained by replacing all diagonal slots by one, is a nearest semi-orthogonal
matrix in Frobenius norm. A zero singular value within the rectangular diagonal still gives
one in the thin product; any padded singular values outside that diagonal must be zero. -/
theorem isNearestSemiOrthogonal_of_svd {G : Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hU : U ∈ orthogonalGroup (Fin m) ℝ) (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    (hd : ∀ j, 0 ≤ d j) (hz : ∀ j, m ≤ j.val → d j = 0)
    (hG : G = U * (of fun i j => if i.val = j.val then d j else 0) * Vᵀ) :
    G.IsNearestSemiOrthogonal
      (U * (of fun (i : Fin m) (j : Fin n) => if i.val = j.val then (1 : ℝ) else 0) * Vᵀ) := by
  change G.IsNearestSemiOrthogonal (U * rectDiagonal m (fun _ => 1) * Vᵀ)
  exact isNearest_of_svd_signs hU hV hd hz hG (fun _ => 1) (by simp) (by simp)

private theorem rank_eq_diag_support {G : Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hU : U ∈ orthogonalGroup (Fin m) ℝ) (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    (hz : ∀ j, m ≤ j.val → d j = 0) (hG : G = U * rectDiagonal m d * Vᵀ) :
    G.rank = (Finset.univ.filter fun j => d j ≠ 0).card := by
  classical
  let D := rectDiagonal m d
  have hUtU := (mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hVtV := (mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  have hVVt := (mem_orthogonalGroup_iff (Fin n) ℝ).mp hV
  have hdiag : Dᵀ * D = diagonal (fun j => d j ^ (2 : ℕ)) := by
    rw [rectDiagonal_gram]
    congr 1
    funext j
    by_cases hj : j.val < m
    · rw [ite_eq_left hj]
    · simp [hj, hz j (Nat.le_of_not_gt hj)]
  have hgram : Gᵀ * G = V * (Dᵀ * D) * Vᵀ := by
    rw [hG, transpose_mul, transpose_mul, transpose_transpose]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul, D]
  have hdetV : IsUnit V.det := isUnit_det_of_left_inverse hVtV
  have hdetVt : IsUnit Vᵀ.det := isUnit_det_of_left_inverse hVVt
  rw [← rank_transpose_mul_self G, hgram, rank_mul_eq_left_of_isUnit_det _ _ hdetVt,
    rank_mul_eq_right_of_isUnit_det _ _ hdetV, hdiag, rank_diagonal]
  simp only [pow_ne_zero_iff (by decide : (2 : ℕ) ≠ 0), Fintype.card_subtype]

private theorem card_diagonal_slots (m n : ℕ) :
    (Finset.univ.filter fun j : Fin n => j.val < m).card = min m n := by
  rw [← Fintype.card_subtype]
  let e : {j : Fin n // j.val < m} ≃ Fin (min m n) :=
    { toFun := fun j => ⟨j.1.val, lt_min j.2 j.1.isLt⟩
      invFun := fun j => ⟨⟨j.val, j.isLt.trans_le (min_le_right _ _)⟩,
        j.isLt.trans_le (min_le_left _ _)⟩
      left_inv := fun j => Subtype.ext (Fin.ext rfl)
      right_inv := fun j => Fin.ext rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

private theorem rank_full_iff_diagonal_support {G : Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hU : U ∈ orthogonalGroup (Fin m) ℝ) (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    (hz : ∀ j, m ≤ j.val → d j = 0) (hG : G = U * rectDiagonal m d * Vᵀ) :
    G.rank = min m n ↔ ∀ j, j.val < m → d j ≠ 0 := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun j => d j ≠ 0
  let a : Finset (Fin n) := Finset.univ.filter fun j => j.val < m
  have hs : s ⊆ a := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, lt_of_not_ge (fun h => hj.2 (hz j h))⟩
  have ha : a.card = min m n := card_diagonal_slots m n
  change G.rank = min m n ↔ _
  rw [rank_eq_diag_support hU hV hz hG, ← ha]
  change s.card = a.card ↔ _
  constructor
  · intro h j hj
    have he := Finset.eq_of_subset_of_card_le hs h.ge
    have hmem : j ∈ s := he ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    exact (Finset.mem_filter.mp hmem).2
  · intro h
    congr 1
    apply Finset.Subset.antisymm hs
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h j (Finset.mem_filter.mp hj).2⟩

private theorem diagonal_eq_one_of_maximum {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsSemiOrthogonal) (d : Fin n → ℝ) (hd : ∀ j, 0 ≤ d j)
    (hmax : trace (Aᵀ * rectDiagonal m d) = ∑ j, d j) (j : Fin n)
    (hj : j.val < m) (hp : 0 < d j) : A ⟨j.val, hj⟩ j = 1 := by
  let term (j : Fin n) := if h : j.val < m then A ⟨j.val, h⟩ j * d j else 0
  have hle (i : Fin n) (_ : i ∈ Finset.univ) : term i ≤ d i := by
    dsimp only [term]
    split_ifs with hi
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (hA.abs_apply_le_one ⟨i.val, hi⟩ i)) (hd i)
    · exact hd i
  rw [trace_pairing_rectDiagonal] at hmax
  have he := (Finset.sum_eq_sum_iff_of_le hle).mp hmax j (Finset.mem_univ j)
  rw [show term j = A ⟨j.val, hj⟩ j * d j by simp [term, hj]] at he
  exact mul_right_cancel₀ hp.ne' (he.trans (one_mul (d j)).symm)

private theorem other_eq_zero {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hs : ∑ l, f l ^ (2 : ℕ) = 1) {i j : ι} (hi : f i = 1) (hj : j ≠ i) : f j = 0 := by
  classical
  have h := Finset.sum_erase_add Finset.univ (fun l => f l ^ (2 : ℕ)) (Finset.mem_univ i)
  rw [hs, hi, one_pow] at h
  have hz : ∑ l ∈ Finset.univ.erase i, f l ^ (2 : ℕ) = 0 := by linarith
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg (f l))).mp
    hz j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
  by_contra hne
  exact (pow_ne_zero 2 hne) hz'

private theorem eq_rectDiagonal_of_diagonal_eq_one {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsSemiOrthogonal) (hd : ∀ j (hj : j.val < m), A ⟨j.val, hj⟩ j = 1) :
    A = rectDiagonal m (fun _ => 1) := by
  ext i j
  by_cases h : i.val = j.val
  · have hj : j.val < m := h ▸ i.isLt
    have hi : (⟨j.val, hj⟩ : Fin m) = i := Fin.ext h.symm
    simpa only [hi, rectDiagonal, of_apply, ite_eq_left h] using hd j hj
  have hz : A i j = 0 := by
    rcases hA with hr | hc
    · have hcap := (rank_mul_le_left A Aᵀ).trans A.rank_le_card_width
      rw [hr, rank_one, Fintype.card_fin, Fintype.card_fin] at hcap
      let l : Fin n := ⟨i.val, i.isLt.trans_le hcap⟩
      have hdiag : A i l = 1 := hd l i.isLt
      have hs : ∑ a, (A i a) ^ (2 : ℕ) = 1 := by
        calc
          _ = (A * Aᵀ) i i := by simp only [Matrix.mul_apply, transpose_apply, pow_two]
          _ = _ := by rw [hr, one_apply_eq]
      exact other_eq_zero (A i) hs hdiag (fun e => h (congrArg Fin.val e).symm)
    · have hcap := (rank_mul_le_left Aᵀ A).trans Aᵀ.rank_le_card_width
      rw [hc, rank_one, Fintype.card_fin, Fintype.card_fin] at hcap
      have hj := j.isLt.trans_le hcap
      let l : Fin m := ⟨j.val, hj⟩
      have hs : ∑ a, (A a j) ^ (2 : ℕ) = 1 := by
        calc
          _ = (Aᵀ * A) j j := by simp only [Matrix.mul_apply, transpose_apply, pow_two]
          _ = _ := by rw [hc, one_apply_eq]
      exact other_eq_zero (fun a => A a j) hs (hd j hj) (fun e : i = l => h (congrArg Fin.val e))
  simpa only [rectDiagonal, of_apply, ite_eq_right h] using hz

private theorem trace_eq_sum_of_nearest {G A : Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hU : U ∈ orthogonalGroup (Fin m) ℝ) (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    (hd : ∀ j, 0 ≤ d j) (hz : ∀ j, m ≤ j.val → d j = 0)
    (hG : G = U * rectDiagonal m d * Vᵀ) (hA : G.IsNearestSemiOrthogonal A) :
    trace (Aᵀ * G) = ∑ j, d j := by
  let E := U * rectDiagonal m (fun _ => 1) * Vᵀ
  have hE : E.IsSemiOrthogonal := semiOrthogonal_mul_orthogonal
    (rectDiagonal_semiOrthogonal (fun _ => 1) (by simp)) hU hV
  have he : trace (Eᵀ * G) = ∑ j, d j := by
    rw [hG, trace_pairing_mul_orthogonal _ _ hU hV,
      trace_pairing_rectDiagonal_eq d (fun _ => 1) hz (by simp)]
  refine le_antisymm (trace_pairing_le_of_svd hA.1 hU hV hd hG) ?_
  simpa only [he] using (norm_sub_le_iff_trace_pairing_le hA.1 hE G).mp (hA.2 E hE)

private theorem nearest_eq_thin_of_fullRank {G A : Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hU : U ∈ orthogonalGroup (Fin m) ℝ) (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    (hd : ∀ j, 0 ≤ d j) (hz : ∀ j, m ≤ j.val → d j = 0)
    (hG : G = U * rectDiagonal m d * Vᵀ) (hfull : G.rank = min m n)
    (hA : G.IsNearestSemiOrthogonal A) : A = U * rectDiagonal m (fun _ => 1) * Vᵀ := by
  let X := Uᵀ * A * V
  have hX : X.IsSemiOrthogonal := by
    simpa only [X, transpose_transpose] using
      semiOrthogonal_mul_orthogonal hA.1 (orthogonal_transpose hU) (orthogonal_transpose hV)
  have hback : U * X * Vᵀ = A := undo_orthogonal_coordinates A hU hV
  have hobj := trace_eq_sum_of_nearest hU hV hd hz hG hA
  rw [hG, ← hback, trace_pairing_mul_orthogonal _ _ hU hV] at hobj
  have hd' := (rank_full_iff_diagonal_support hU hV hz hG).mp hfull
  have he : X = rectDiagonal m (fun _ => 1) := eq_rectDiagonal_of_diagonal_eq_one hX
    (fun j hj => diagonal_eq_one_of_maximum hX d hd hobj j hj
      (lt_of_le_of_ne (hd j) (hd' j hj).symm))
  exact hback.symm.trans (by rw [he])

private theorem exists_distinct_nearest_of_not_fullRank {G : Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hU : U ∈ orthogonalGroup (Fin m) ℝ) (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    (hd : ∀ j, 0 ≤ d j) (hz : ∀ j, m ≤ j.val → d j = 0)
    (hG : G = U * rectDiagonal m d * Vᵀ) (hfull : G.rank ≠ min m n) :
    ∃ A B, G.IsNearestSemiOrthogonal A ∧ G.IsNearestSemiOrthogonal B ∧ A ≠ B := by
  classical
  have hn : ¬ ∀ j : Fin n, j.val < m → d j ≠ 0 :=
    fun h => hfull ((rank_full_iff_diagonal_support hU hV hz hG).mpr h)
  push Not at hn
  obtain ⟨j, hj, hzero⟩ := hn
  let signs (i : Fin n) : ℝ := if i = j then -1 else 1
  have hs : ∀ i, i.val < m → signs i ^ (2 : ℕ) = 1 := by
    intro i _
    by_cases h : i = j <;> norm_num [signs, h]
  have hpos : ∀ i, d i ≠ 0 → signs i = 1 := by
    intro i hi
    have h : i ≠ j := fun e => hi (e ▸ hzero)
    simp [signs, h]
  refine ⟨_, _, isNearest_of_svd_signs hU hV hd hz hG (fun _ => 1) (by simp) (by simp),
    isNearest_of_svd_signs hU hV hd hz hG signs hs hpos, ?_⟩
  intro h
  have hleft := (mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hright := (mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  have he := congrArg (fun M : Matrix (Fin m) (Fin n) ℝ => Uᵀ * M * V) h
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hleft, Matrix.one_mul, hright,
    Matrix.mul_one] at he
  have he' := congrFun (congrFun he (⟨j.val, hj⟩ : Fin m)) j
  norm_num [rectDiagonal, signs] at he'

open MathlibExt.LinearAlgebra.Matrix.RealSVDWanted in
/-- A real rectangular matrix has a unique nearest semi-orthogonal matrix in Frobenius norm
if and only if its rank is `min m n`. At deficient rank there are two distinct minimizers. -/
theorem existsUnique_isNearestSemiOrthogonal_iff (G : Matrix (Fin m) (Fin n) ℝ) :
    (∃! A, G.IsNearestSemiOrthogonal A) ↔ G.rank = min m n := by
  obtain ⟨U, V, d, hd, hz, hU, hV, hG⟩ := real_singular_value_decomposition m n G
  constructor
  · intro h
    by_contra hn
    obtain ⟨A, B, ha, hb, hab⟩ := exists_distinct_nearest_of_not_fullRank hU hV hd hz hG hn
    exact hab (h.unique ha hb)
  · intro h
    refine ⟨_, isNearest_of_svd_signs hU hV hd hz hG (fun _ => 1) (by simp) (by simp), ?_⟩
    intro A ha
    exact nearest_eq_thin_of_fullRank hU hV hd hz hG h ha

open MathlibExt.LinearAlgebra.Matrix.RealSVDWanted in
/-- At full rank `min m n`, the canonical polar factor of a real `m × n` matrix is its
unique nearest semi-orthogonal matrix in Frobenius norm. -/
theorem isNearestSemiOrthogonal_iff_eq_polarFactor_of_fullRank (G A : Matrix (Fin m) (Fin n) ℝ)
    (hfull : G.rank = min m n) : G.IsNearestSemiOrthogonal A ↔ A = G.polarFactor := by
  let h := real_singular_value_decomposition m n G
  let U := h.choose
  let V := h.choose_spec.choose
  let d := h.choose_spec.choose_spec.choose
  have spec : (∀ j, 0 ≤ d j) ∧ (∀ j, m ≤ j.val → d j = 0) ∧
      U ∈ orthogonalGroup (Fin m) ℝ ∧ V ∈ orthogonalGroup (Fin n) ℝ ∧
      G = U * rectDiagonal m d * Vᵀ := h.choose_spec.choose_spec.choose_spec
  obtain ⟨hd, hz, hU, hV, hG⟩ := spec
  have he : G.polarFactor = U * rectDiagonal m (fun _ => 1) * Vᵀ := by
    change U * rectDiagonal m (fun j => if 0 < d j then 1 else 0) * Vᵀ = _
    have hslot := (rank_full_iff_diagonal_support hU hV hz hG).mp hfull
    have hm : rectDiagonal m (fun j => if 0 < d j then 1 else 0) = rectDiagonal m (fun _ => 1) := by
      ext i j
      by_cases hj : i.val = j.val
      · have hj' : j.val < m := hj ▸ i.isLt
        have hp : 0 < d j := lt_of_le_of_ne (hd j) (hslot j hj').symm
        simp [rectDiagonal, hj, hp]
      · simp [rectDiagonal, hj]
    rw [hm]
  rw [he]
  exact ⟨nearest_eq_thin_of_fullRank hU hV hd hz hG hfull,
    fun hA => hA.symm ▸ isNearest_of_svd_signs hU hV hd hz hG (fun _ => 1) (by simp) (by simp)⟩

/-- In the coordinates of a real rectangular SVD, a semi-orthogonal matrix minimizes the
Frobenius distance to `G` precisely when its diagonal entry is one at every positive singular
value. No entry is prescribed by a zero singular value. -/
theorem isNearestSemiOrthogonal_iff_of_svd {G A : Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hU : U ∈ orthogonalGroup (Fin m) ℝ) (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    (hd : ∀ j, 0 ≤ d j) (hz : ∀ j, m ≤ j.val → d j = 0)
    (hG : G = U * (of fun i j => if i.val = j.val then d j else 0) * Vᵀ)
    (hA : A.IsSemiOrthogonal) : G.IsNearestSemiOrthogonal A ↔
      ∀ (j : Fin n) (hj : j.val < m), 0 < d j → (Uᵀ * A * V) ⟨j.val, hj⟩ j = 1 := by
  change G = U * rectDiagonal m d * Vᵀ at hG
  let X := Uᵀ * A * V
  have hX : X.IsSemiOrthogonal := by
    simpa only [X, transpose_transpose] using
      semiOrthogonal_mul_orthogonal hA (orthogonal_transpose hU) (orthogonal_transpose hV)
  have hback : U * X * Vᵀ = A := undo_orthogonal_coordinates A hU hV
  have hobj : trace (Aᵀ * G) = trace (Xᵀ * rectDiagonal m d) := by
    rw [hG, ← hback, trace_pairing_mul_orthogonal _ _ hU hV]
  constructor
  · intro h
    have htrace := trace_eq_sum_of_nearest hU hV hd hz hG h
    rw [hobj] at htrace
    exact fun j hj hp => diagonal_eq_one_of_maximum hX d hd htrace j hj hp
  · intro h
    have hmax : trace (Xᵀ * rectDiagonal m d) = ∑ j, d j :=
      trace_pairing_rectDiagonal_eq_sum X d hz fun j hj hp =>
        h j hj (lt_of_le_of_ne (hd j) (Ne.symm hp))
    refine ⟨hA, fun B hB => (norm_sub_le_iff_trace_pairing_le hA hB G).mpr ?_⟩
    simpa only [hobj, hmax] using trace_pairing_le_of_svd hB hU hV hd hG

end

end Matrix
