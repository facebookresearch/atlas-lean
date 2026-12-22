/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import MathlibExt.LinearAlgebra.Matrix.HadamardDeterminant
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Growth in Gaussian elimination with complete pivoting -/

public section
namespace Matrix

/-- **Exact Gaussian elimination with complete pivoting.** The row and column orders list the
chosen pivot rows and columns. At stage $k$, the top left $(n-k)\times(n-k)$ corner of $S_k$
is the active matrix in these orders. Its first entry has largest modulus (ties allowed).
Each pivot used for division is nonzero. Deleting its row and column after elimination
gives the next active matrix. Entries
outside these corners play no role.

Source: A. Edelman and J. Urschel, *Some new results on the maximum growth factor in Gaussian
elimination*, SIAM J. Matrix Anal. Appl. 45 (2024), 967–991,
[DOI](https://doi.org/10.1137/23M1571903), read in
[arXiv:2303.04892v4](https://arxiv.org/pdf/2303.04892v4), §1.3 pp. 4–5, for the updates and
the complete-pivot condition in pivot order. -/
@[expose] def IsCompletePivotTrace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (S : ℕ → Matrix ℕ ℕ ℝ) : Prop :=
  (∃ r c : Equiv.Perm (Fin n), ∀ i j : Fin n, S 0 i j = A (r i) (c j)) ∧
  (∀ k i j, k + i < n → k + j < n → |S k i j| ≤ |S k 0 0|) ∧
  (∀ k, k + 1 < n → S k 0 0 ≠ 0) ∧
  ∀ k i j, k + 1 + i < n → k + 1 + j < n → S (k + 1) i j =
    S k (i + 1) (j + 1) - S k (i + 1) 0 * S k 0 (j + 1) / S k 0 0

/-- **Element growth in an elimination trace.** For a nonzero input of positive order, the
growth factor is the maximum absolute entry among all active matrices, including the input,
divided by the maximum absolute input entry. Only the active $(n-k)\times(n-k)$ corners of
$S_k$ enter the numerator.

Source: A. Edelman and J. Urschel, *Some new results on the maximum growth factor in Gaussian
elimination*, SIAM J. Matrix Anal. Appl. 45 (2024), 967–991,
[DOI](https://doi.org/10.1137/23M1571903), read in
[arXiv:2303.04892v4](https://arxiv.org/pdf/2303.04892v4), §1.3 p. 4, definition of $g(A)$. -/
@[expose] noncomputable def eliminationGrowthFactor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (S : ℕ → Matrix ℕ ℕ ℝ) : ℝ :=
  sSup {x : ℝ | ∃ k i j : ℕ, k + i < n ∧ k + j < n ∧ |S k i j| = x} /
    sSup (Set.range fun ij : Fin n × Fin n ↦ |A ij.1 ij.2|)

namespace CompletePivot
open Finset Real

private abbrev block (S : ℕ → Matrix ℕ ℕ ℝ) (k m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  of fun i j ↦ S k i.val j.val

private lemma schur {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (nz : M 0 0 ≠ 0) :
    M.det = M 0 0 * (of fun i j : Fin m ↦
      M i.succ j.succ - M i.succ 0 * M 0 j.succ / M 0 0).det := by
  let e : Unit ⊕ Fin m ≃ Fin (m + 1) := {
    toFun := Sum.elim (fun _ ↦ 0) Fin.succ
    invFun := Fin.cases (.inl ()) Sum.inr
    left_inv := by rintro (⟨⟩ | i) <;> simp
    right_inv := by intro i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp }
  let P : Matrix Unit Unit ℝ := of fun _ _ ↦ M 0 0
  let B : Matrix Unit (Fin m) ℝ := of fun _ j ↦ M 0 j.succ
  let C : Matrix (Fin m) Unit ℝ := of fun i _ ↦ M i.succ 0 / M 0 0
  let D := of fun i j : Fin m ↦ M i.succ j.succ - M i.succ 0 * M 0 j.succ / M 0 0
  have fac : M.submatrix e e = fromBlocks (1 : Matrix Unit Unit ℝ) 0 C 1 * fromBlocks P B 0 D := by
    rw [fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    ext (i | i) (j | j)
    · rfl
    · rfl
    · change M i.succ 0 = (C * P) i j; rw [Matrix.mul_apply]; simp [C, P, nz]
    · change M i.succ j.succ = (C * B) i j + D i j; rw [Matrix.mul_apply]; simp [C, B, D]; ring
  rw [← det_submatrix_equiv_self e M, fac, det_mul, det_fromBlocks_zero₁₂,
    det_fromBlocks_zero₂₁, det_one, det_one, one_mul, one_mul, det_unique]; rfl

private lemma det_block {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {S : ℕ → Matrix ℕ ℕ ℝ}
    (h : A.IsCompletePivotTrace S) (k m : ℕ) (fits : k + m ≤ n) :
    (block S k m).det = ∏ j ∈ range m, S (k + j) 0 0 := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ']; simp only [Nat.add_zero]
    by_cases nz : S k 0 0 = 0
    · have zero : block S k (m + 1) = 0 := by
        ext i j; apply abs_nonpos_iff.mp
        simpa [nz] using h.2.1 k i j (by omega) (by omega)
      simp [zero, nz]
    · rw [schur _ nz]
      have next : (of fun i j : Fin m ↦ (block S k (m + 1)) i.succ j.succ -
          (block S k (m + 1)) i.succ 0 * (block S k (m + 1)) 0 j.succ / (block S k (m + 1)) 0 0) =
          block S (k + 1) m := by ext i j; exact (h.2.2.2 k i j (by omega) (by omega)).symm
      rw [next, ih _ (by omega)]; simp only [block, of_apply, Fin.val_zero]; rw [mul_comm]; congr 1
      exact prod_congr rfl fun j _ ↦ by rw [show k + 1 + j = k + (j + 1) by omega]

private lemma block_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {S : ℕ → Matrix ℕ ℕ ℝ}
    (h : A.IsCompletePivotTrace S) {k m : ℕ} (fits : k + m ≤ n) :
    (∏ j ∈ range m, |S (k + j) 0 0|) ≤ (sqrt m * |S k 0 0|) ^ m := by
  let B := block S k m
  have H := MathlibExt.LinearAlgebra.Matrix.HadamardDeterminant.hadamard_determinant_inequality
    (B.map (algebraMap ℝ ℂ))
  have detC : (B.map (algebraMap ℝ ℂ)).det = (B.det : ℂ) :=
    ((algebraMap ℝ ℂ).map_det B).symm
  rw [detC, Complex.norm_real, Real.norm_eq_abs] at H
  rw [← Finset.abs_prod, ← det_block h _ _ fits]
  apply H.trans
  calc ∏ i : Fin m, sqrt (∑ j : Fin m, Complex.normSq ((B.map (algebraMap ℝ ℂ)) i j)) ≤
      ∏ _i : Fin m, (sqrt m * |S k 0 0|) := by
        apply prod_le_prod₀ (fun _ _ ↦ sqrt_nonneg _); intro i _
        rw [← sqrt_sq (abs_nonneg (S k 0 0)), ← sqrt_mul (Nat.cast_nonneg m)]
        apply sqrt_le_sqrt
        calc ∑ j : Fin m, Complex.normSq ((B.map (algebraMap ℝ ℂ)) i j) ≤
            ∑ _j : Fin m, |S k 0 0| ^ 2 := by
              apply sum_le_sum; intro j _
              change Complex.normSq ((S k i j : ℝ) : ℂ) ≤ _
              have ij := h.2.1 k i j (by omega) (by omega)
              rw [Complex.normSq_ofReal, ← pow_two]
              simpa only [sq_abs] using
                (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr ij
             _ = _ := by simp
       _ = _ := by simp

private noncomputable abbrev correction (m : ℕ) := ∑ j ∈ Icc 2 m, log j / (2 * ((j : ℝ) - 1))
private noncomputable abbrev bound (n : ℕ) :=
  sqrt n * sqrt (∏ j ∈ Icc 2 n, (j : ℝ) ^ (1 / ((j : ℝ) - 1)))

private lemma log_bound {n : ℕ} (hn : 0 < n) : log (bound n) = log n / 2 + correction n := by
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have ps (j : ℕ) (hj : j ∈ Icc 2 n) : 0 < (j : ℝ) ^ (1 / ((j : ℝ) - 1)) :=
    rpow_pos_of_pos (by exact_mod_cast (show 0 < j by have := (mem_Icc.mp hj).1; omega)) _
  rw [bound, log_mul (sqrt_pos.mpr np).ne' (sqrt_pos.mpr (prod_pos ps)).ne', log_sqrt np.le,
    log_sqrt (prod_pos ps).le, log_prod (fun j hj ↦ (ps j hj).ne'), Finset.sum_div]
  congr 1; apply sum_congr rfl; intro j hj
  have jp : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by have := (mem_Icc.mp hj).1; omega)
  rw [log_rpow jp, div_mul_eq_mul_div, one_mul, div_div, mul_comm ((j : ℝ) - 1)]

private lemma pivot_bound {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    {S : ℕ → Matrix ℕ ℕ ℝ} (h : A.IsCompletePivotTrace S) (ns : A.det ≠ 0) {k : ℕ} (hk : k < n) :
    |S k 0 0| ≤ bound n * |S 0 0 0| := by
  let a (j : ℕ) := |S j 0 0|
  obtain ⟨r, c, start⟩ := h.1
  have H : block S 0 n = A.submatrix r c := by ext i j; exact start i j
  have total := congrArg abs (det_block h 0 n (by omega))
  rw [H, abs_det_submatrix_equiv_equiv, abs_prod] at total
  have pos (j : ℕ) (hj : j < n) : 0 < a j := by
    dsimp [a]; apply abs_pos.mpr; intro z
    have bad := prod_eq_zero (f := fun i ↦ |S (0 + i) 0 0|) (mem_range.mpr hj)
      (show |S (0 + j) 0 0| = 0 by simp [z])
    exact (abs_pos.mpr ns).ne' (total.trans bad)
  let L (m : ℕ) := ∑ j ∈ range m, log (a (k + 1 - m + j))
  have localBound (m : ℕ) (hm : 0 < m) (md : m ≤ k + 1) :
      L m ≤ m * (log m / 2 + log (a (k + 1 - m))) := by
    have fits : k + 1 - m + m ≤ n := by omega
    have th := block_bound h (k := k + 1 - m) (m := m) fits
    change (∏ j ∈ range m, a (k + 1 - m + j)) ≤ (sqrt m * a (k + 1 - m)) ^ m at th
    have pp (i) (hi : i ∈ range m) := pos (k + 1 - m + i) (by have := mem_range.mp hi; omega)
    have mp : (0 : ℝ) < m := by exact_mod_cast hm
    have line := log_le_log (prod_pos pp) th
    rw [log_prod (fun i hi ↦ (pp i hi).ne'), log_pow, log_mul (sqrt_pos.mpr mp).ne'
      (pos _ (by omega)).ne', log_sqrt mp.le] at line
    exact line
  have telesc (m : ℕ) (hm : 0 < m) (md : m ≤ k + 1) :
      log (a k) ≤ L m / m + correction m := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases mz : m = 0
      · subst m; simp [L, correction]
      have mp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have step := localBound (m + 1) hm md
      have recL : L (m + 1) = L m + log (a (k - m)) := by
        dsimp [L]; rw [sum_range_succ']; simp only [Nat.add_zero]; congr 1
        · apply sum_congr rfl; intro i _; congr 2; omega
        · congr 2; omega
      have recC : correction (m + 1) = correction m + log (m + 1) / (2 * (m : ℝ)) := by
        dsimp [correction]; rw [sum_Icc_succ_top (by omega)]; push_cast; ring_nf
      have prev := ih (by omega) (by omega)
      rw [recC]; apply prev.trans; rw [← add_assoc, add_comm _ (correction m), add_assoc]
      suffices bal : L m / (m : ℝ) ≤ L (m + 1) / (m + 1 : ℕ) + log (m + 1) / (2 * (m : ℝ)) by
        linarith
      rw [recL] at step ⊢; rw [show k + 1 - (m + 1) = k - m by omega] at step
      push_cast at step ⊢; field_simp at step ⊢; nlinarith
  have last := telesc (k + 1) (by omega) le_rfl
  have endB := localBound (k + 1) (by omega) le_rfl
  simp only [Nat.sub_self] at endB
  have fit : L (k + 1) / (k + 1 : ℕ) ≤ log (k + 1 : ℕ) / 2 + log (a 0) := by
    apply (div_le_iff₀ (by exact_mod_cast (show 0 < k + 1 by omega))).mpr; linarith
  have mon : correction (k + 1) ≤ correction n := by
    apply sum_le_sum_of_subset_of_nonneg (fun j hj ↦ mem_Icc.mpr ⟨(mem_Icc.mp hj).1,
      (mem_Icc.mp hj).2.trans (by omega)⟩)
    intro j hj _; have jp : (2 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
    exact div_nonneg (log_nonneg (by linarith)) (by linarith)
  have logmono := log_le_log (show (0 : ℝ) < (k + 1 : ℕ) by positivity)
    (show ((k + 1 : ℕ) : ℝ) ≤ n by exact_mod_cast (show k + 1 ≤ n by omega))
  have bp : 0 < bound n := by
    apply mul_pos (sqrt_pos.mpr (by exact_mod_cast hn)) (sqrt_pos.mpr (prod_pos ?_))
    intro j hj; apply rpow_pos_of_pos
    exact_mod_cast (show 0 < j by have := (mem_Icc.mp hj).1; omega)
  apply (log_le_log_iff (pos k hk) (mul_pos bp (pos 0 hn))).mp
  rw [log_mul bp.ne' (pos 0 hn).ne', log_bound hn]; linarith

end CompletePivot

open CompletePivot Finset Real in
/-- **Wilkinson's growth bound for Gaussian elimination with complete pivoting.** For every
nonsingular real $n\times n$ matrix of positive order, any sequence of complete pivot choices
in exact arithmetic has element growth at most
$\sqrt n\,\big(\prod_{j=2}^n j^{1/(j-1)}\big)^{1/2}$, including choices among tied maxima.

Source: A. Edelman and J. Urschel, *Some new results on the maximum growth factor in Gaussian
elimination*, SIAM J. Matrix Anal. Appl. 45 (2024), 967–991,
[DOI](https://doi.org/10.1137/23M1571903), read in
[arXiv:2303.04892v4](https://arxiv.org/pdf/2303.04892v4), §1.4 (1.1) p. 5, attributed there
to Wilkinson [35, Equation 4.15] (not read). This is the real case of their complex bound. -/
theorem eliminationGrowthFactor_le_wilkinson {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (ns : A.det ≠ 0) {S : ℕ → Matrix ℕ ℕ ℝ} (h : A.IsCompletePivotTrace S) :
    A.eliminationGrowthFactor S ≤ sqrt n * sqrt (∏ j ∈ Icc 2 n, (j : ℝ) ^ (1 / ((j : ℝ) - 1))) := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨r, c, start⟩ := h.1
  have dom := h.2.1 0
  have great : IsGreatest (Set.range fun ij : Fin n × Fin n ↦ |A ij.1 ij.2|) |S 0 0 0| := by
    refine ⟨⟨(r 0, c 0), ?_⟩, ?_⟩
    · change |A (r 0) (c 0)| = _; rw [← start]; simp
    · rintro x ⟨⟨i, j⟩, rfl⟩; change |A i j| ≤ _
      rw [← r.apply_symm_apply i, ← c.apply_symm_apply j, ← start]
      exact dom _ _ (by simp) (by simp)
  have nz : 0 < |S 0 0 0| := by
    by_contra! bad; apply ns
    have zero : A = 0 := by
      ext i j; apply abs_nonpos_iff.mp
      exact (great.2 (Set.mem_range_self (i, j))).trans bad
    simp [zero]
  rw [eliminationGrowthFactor, great.csSup_eq]; apply (div_le_iff₀ nz).mpr
  apply csSup_le
  · exact ⟨|S 0 0 0|, 0, 0, 0, by omega, by omega, rfl⟩
  rintro x ⟨k, i, j, hi, hj, rfl⟩
  exact (h.2.1 k i j hi hj).trans (pivot_bound hn h ns (by omega))

end Matrix
