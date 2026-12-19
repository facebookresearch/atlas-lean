/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.Toeplitz
public import MathlibExt.LinearAlgebra.Matrix.LowerToeplitz
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The Gohberg–Semencul formula for an inverse Toeplitz matrix

The first and last columns determine the inverse when its upper left entry is nonzero.
The leading and trailing principal blocks of a Toeplitz matrix coincide. Eliminating the
opposite endpoints in the inverse therefore gives a recurrence along its diagonals. Products
of triangular Toeplitz matrices sum precisely this recurrence, including the boundary rows.
-/

public section

open MetaMathlibExt

namespace Matrix
namespace GohbergSemencul

variable {n : ℕ}

private abbrev Mat (n : ℕ) := Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ

private lemma reflect {T : Mat n} (ht : IsToeplitzMatrix T) (i j : Fin (n + 1)) :
    T⁻¹ i j = T⁻¹ j.rev i.rev := by
  have eq : Tᵀ.submatrix Fin.revPerm Fin.revPerm = T := by
    ext a b; obtain ⟨c, h⟩ := ht
    change T b.rev a.rev = T a b; rw [h, h]; congr 1
    simp only [Fin.val_rev]; omega
  have inv := congrArg (fun M : Mat n ↦ M⁻¹) eq
  rw [inv_submatrix_equiv, ← transpose_nonsing_inv] at inv
  exact (congrArg (fun M : Mat n ↦ M i j) inv).symm

private lemma adjacent {T : Mat n} (ht : IsToeplitzMatrix T) (u : IsUnit T)
    (nz : T⁻¹ 0 0 ≠ 0) (i j : Fin n) :
    T⁻¹ 0 0 * (T⁻¹ i.succ j.succ - T⁻¹ i.castSucc j.castSucc) =
      T⁻¹ i.succ 0 * T⁻¹ 0 j.succ - T⁻¹ i.castSucc (Fin.last n) * T⁻¹ (Fin.last n) j.castSucc := by
  let B := T⁻¹
  let a := B 0 0
  let z := Fin.last n
  let P := T.submatrix Fin.succ Fin.succ
  have pt : P = T.submatrix Fin.castSucc Fin.castSucc := by
    ext h k; obtain ⟨c, hc⟩ := ht; change T h.succ k.succ = T h.castSucc k.castSucc; rw [hc, hc]
    congr 1; simp
  have d : B z z = a := by simpa only [z, a, B, Fin.rev_last] using reflect ht z z
  have tb : T * B = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp u)
  have bt : B * T = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp u)
  let L : Matrix (Fin n) (Fin n) ℝ := fun h k ↦ a * B h.succ k.succ - B h.succ 0 * B 0 k.succ
  let R : Matrix (Fin n) (Fin n) ℝ := fun h k ↦
    a * B h.castSucc k.castSucc - B h.castSucc z * B z k.castSucc
  have left : P * L = a • 1 := by
    ext h k
    have e₁ := congrArg (fun M : Mat n ↦ M h.succ k.succ) tb
    have e₂ := congrArg (fun M : Mat n ↦ M h.succ 0) tb
    change (T * B) h.succ k.succ = _ at e₁; change (T * B) h.succ 0 = _ at e₂
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at e₁ e₂
    simp only [Matrix.one_apply, Fin.succ_inj, Fin.succ_ne_zero, ite_false] at e₁ e₂
    change (∑ l : Fin n, T h.succ l.succ * (a * B l.succ k.succ - B l.succ 0 * B 0 k.succ)) = a * _
    simp_rw [mul_sub, mul_left_comm _ a, ← mul_assoc _ _ (B 0 k.succ)]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    change _ = a * (if h = k then 1 else 0)
    change T h.succ 0 * a + _ = 0 at e₂
    linear_combination a * e₁ - (B 0 k.succ) * e₂
  have right : R * P = a • 1 := by
    rw [pt]; ext h k
    have e₁ := congrArg (fun M : Mat n ↦ M h.castSucc k.castSucc) bt
    have e₂ := congrArg (fun M : Mat n ↦ M z k.castSucc) bt
    change (B * T) h.castSucc k.castSucc = _ at e₁; change (B * T) z k.castSucc = _ at e₂
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at e₁ e₂
    have hz : z ≠ k.castSucc := Fin.ne_of_gt k.castSucc_lt_last
    simp only [Matrix.one_apply, Fin.castSucc_inj, hz, ite_false, d, z] at e₁ e₂
    change (∑ l : Fin n, (a * B h.castSucc l.castSucc - B h.castSucc z * B z l.castSucc) *
      T l.castSucc k.castSucc) = a * _
    simp_rw [sub_mul, mul_assoc]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change _ = a * (if h = k then 1 else 0)
    change _ + a * T z k.castSucc = 0 at e₂
    linear_combination a * e₁ - (B h.castSucc z) * e₂
  have eq : a • L = a • R := calc
    a • L = (R * P) * L := by rw [right, Matrix.smul_mul, Matrix.one_mul]
    _ = a • R := by rw [Matrix.mul_assoc, left, Matrix.mul_smul, Matrix.mul_one]
  have ij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) eq
  change a * L i j = a * R i j at ij
  have red := mul_left_cancel₀ nz ij
  change a * B i.succ j.succ - B i.succ 0 * B 0 j.succ =
    a * B i.castSucc j.castSucc - B i.castSucc z * B z j.castSucc at red
  change a * (B i.succ j.succ - B i.castSucc j.castSucc) = _
  linear_combination red

-- Restrict the existing natural-index lower Toeplitz matrix to its finite leading block.
private abbrev low (v : Fin (n + 1) → ℝ) : Mat n :=
  (lowerToeplitz (fun k ↦ v (Fin.ofNat (n + 1) k))).submatrix Fin.val Fin.val

private abbrev shift (v : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (α := fun _ ↦ ℝ) 0 (fun i ↦ v i.castSucc)

private lemma low_col (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : low v i 0 = v i := by
  change (if 0 ≤ i.val then v _ else 0) = _; simp [Fin.ofNat, Nat.mod_eq_of_lt i.isLt]

private lemma low_row (v : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (hj : j ≠ 0) : low v 0 j = 0 := by
  have h : ¬j.val ≤ 0 := by intro h; exact hj (Fin.ext (Nat.eq_zero_of_le_zero h))
  change (if j.val ≤ 0 then _ else 0) = 0; exact ite_eq_right h

private abbrev pair (v w : Fin (n + 1) → ℝ) : Mat n := low v * (low w)ᵀ

private lemma first_col (v w : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    pair v w i 0 = v i * w 0 := by
  change (∑ k, low v i k * low w 0 k) = _
  rw [Finset.sum_eq_single 0]
  · rw [low_col, low_col]
  · intro k _ hk; rw [low_row w k hk, mul_zero]
  · simp

private lemma first_row (v w : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    pair v w 0 j = v 0 * w j := by
  change (∑ k, low v 0 k * low w j k) = _
  rw [Finset.sum_eq_single 0]
  · rw [low_col, low_col]
  · intro k _ hk; rw [low_row v k hk, zero_mul]
  · simp

private lemma step (v w : Fin (n + 1) → ℝ) (i j : Fin n) :
    pair v w i.succ j.succ = v i.succ * w j.succ + pair v w i.castSucc j.castSucc := by
  change (∑ k, low v i.succ k * low w j.succ k) = _ + ∑ k, low v i.castSucc k * low w j.castSucc k
  rw [Fin.sum_univ_succ, low_col, low_col, Fin.sum_univ_castSucc (fun k ↦ low v i.castSucc k * _)]
  have cut : low v i.castSucc (Fin.last n) = 0 := by
    change (if n ≤ i.val then _ else 0) = 0; exact ite_eq_right (Nat.not_le.mpr i.isLt)
  rw [cut, zero_mul, add_zero]; congr 1; apply Finset.sum_congr rfl; intro k _
  simp only [low, submatrix_apply, lowerToeplitz, Fin.val_succ, Fin.val_castSucc,
    Nat.succ_le_succ_iff, Nat.add_sub_add_right]

end GohbergSemencul

open GohbergSemencul in
/-- **Gohberg–Semencul formula from the first and last columns of a Toeplitz inverse.**
Let $T$ be a nonsingular real Toeplitz matrix of order $n+1$, and let $x,y$ be the first and
last columns of $T^{-1}$. Assume $x_0\ne 0$. Write $L(v)$ for the lower triangular Toeplitz
matrix with first column $v$, $Jv$ for reversal, and $Zv=(0,v_0,\ldots,v_{n-1})^T$ for the
downward shift. Then $T^{-1}=x_0^{-1}[L(x)L(Jy)^T-L(Zy)L(ZJx)^T]$. The upper factors are
ordinary transposes: in the second factor the shift is applied *after* reversing $x$.

Source: M. H. Gutknecht and M. Hochbruck, *The Stability of Inversion Formulas for Toeplitz
Matrices*, Linear Algebra and its Applications 223–224 (1995), 307–324,
doi:10.1016/0024-3795(94)00218-3, systems (2.3)–(2.4), p. 309, coefficient indexing, p. 310,
and Theorem 2.3, equation (2.11), p. 312
(https://people.math.ethz.ch/~mhg/pub/mhg-published/58-GutHoc95-LAA223-224.pdf).
The real case is used here. In the first upper factor, the printed interior diagonal entry
$\eta_n$ is read as $\eta_{n-1}$, as required by its first row and Toeplitz structure. -/
theorem inv_eq_gohberg_semencul {n : ℕ} (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (ht : IsToeplitzMatrix T) (u : IsUnit T) (nz : T⁻¹ 0 0 ≠ 0) :
    let x := T⁻¹.col 0
    let y := T⁻¹.col (Fin.last n)
    let L := fun v : Fin (n + 1) → ℝ ↦
      (lowerToeplitz (fun k ↦ v (Fin.ofNat (n + 1) k))).submatrix Fin.val Fin.val
    let Z := fun v : Fin (n + 1) → ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) 0 (fun i ↦ v i.castSucc)
    T⁻¹ = (x 0)⁻¹ • (L x * (L (y ∘ Fin.rev))ᵀ - L (Z y) * (L (Z (x ∘ Fin.rev)))ᵀ) := by
  intro x y L Z
  let B := T⁻¹
  have row₁ (j : Fin (n + 1)) : y j.rev = B 0 j := by
    change T⁻¹ j.rev (Fin.last n) = T⁻¹ 0 j
    simpa only [Fin.rev_zero] using (reflect ht 0 j).symm
  have row₂ (j : Fin (n + 1)) : x j.rev = B (Fin.last n) j := by
    change T⁻¹ j.rev 0 = T⁻¹ (Fin.last n) j
    simpa only [Fin.rev_last] using (reflect ht (Fin.last n) j).symm
  let P := pair x (y ∘ Fin.rev)
  let Q := pair (shift y) (shift (x ∘ Fin.rev))
  have iden (i j : Fin (n + 1)) : x 0 * B i j = P i j - Q i j := by
    induction i using Fin.induction generalizing j with
    | zero =>
      change _ = pair _ _ 0 j - pair _ _ 0 j
      rw [first_row, first_row]
      simp only [Function.comp_apply, row₁, shift, Fin.cons_zero, zero_mul, sub_zero]
    | succ i ih =>
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · change _ = pair _ _ i.succ 0 - pair _ _ i.succ 0
        rw [first_col, first_col]
        simp only [Function.comp_apply, row₁, shift, Fin.cons_zero, mul_zero, sub_zero]
        exact mul_comm _ _
      · change _ = pair _ _ i.succ k.succ - pair _ _ i.succ k.succ
        rw [step, step]
        have prev := ih k.castSucc
        have delta := adjacent ht u nz i k
        change x 0 * (B i.succ k.succ - B i.castSucc k.castSucc) =
          x i.succ * B 0 k.succ - y i.castSucc * B (Fin.last n) k.castSucc at delta
        change x 0 * B i.succ k.succ =
          x i.succ * y k.succ.rev + P i.castSucc k.castSucc -
            (y i.castSucc * x k.castSucc.rev + Q i.castSucc k.castSucc)
        rw [row₁ k.succ, row₂ k.castSucc]; linear_combination delta + prev
  ext i j; change B i j = (x 0)⁻¹ * (P i j - Q i j)
  rw [← iden, inv_mul_cancel_left₀ (show x 0 ≠ 0 from nz)]

end Matrix
