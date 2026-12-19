/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-!
# Borchardt’s determinant–permanent identity

After clearing the denominators of the first row, the difference between the two sides is a
polynomial of degree at most twice the size of a cofactor. The remaining row parameters and
the negatives of all the column parameters give enough zeros to determine this polynomial.
Repeated parameters are handled separately, without dividing by a determinant.
-/

open Matrix Finset Polynomial

namespace Matrix.Borchardt

private noncomputable def cauchy {n : ℕ} (x y : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ (x i + y j)⁻¹

private noncomputable def sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ (M i j)^2

private noncomputable def gaps {n : ℕ} (y : Fin (n + 1) → ℂ) (j : Fin (n + 1)) : ℂ[X] :=
  ∏ l ∈ univ.erase j, (X + C (y l))

private noncomputable def minor {n : ℕ} (x y : Fin (n + 1) → ℂ) (j : Fin (n + 1)) :=
  (cauchy x y).submatrix Fin.succ j.succAbove

private noncomputable def rowPoly {n : ℕ} (y : Fin (n + 1) → ℂ) (a b c : Fin (n + 1) → ℂ) : ℂ[X] :=
  (∑ j, C (a j) * gaps y j ^ 2) - (∑ j, C (b j) * gaps y j) * (∑ j, C (c j) * gaps y j)

section

/- Expansion of the permanent along row zero. -/
private theorem permanent_succ_row_zero {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    A.permanent = ∑ j, A 0 j * (A.submatrix Fin.succ j.succAbove).permanent := by
  cases n with
  | zero => simp [Matrix.permanent_isEmpty]
  | succ n =>
    let f (σ : Equiv.Perm (Fin (n + 2))) := ∏ i, A i (σ i)
    calc
      A.permanent = ∑ σ, f σ := (Matrix.permanent_transpose A).symm
      _ = ∑ p : Fin (n + 2) × Equiv.Perm (Fin (n + 1)), f (Equiv.Perm.decomposeFin'.symm p) :=
        (Equiv.Perm.decomposeFin'.symm.sum_comp f).symm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Matrix.permanent_transpose (A.submatrix Fin.succ j.succAbove), Matrix.permanent,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        dsimp only [f]
        rw [Fin.prod_univ_succ]
        rfl

end

section

/- Unless the omitted index is `j`, the gap product contains `X + C (y j)`. -/
private lemma gaps_eval_neg_of_ne {n : ℕ} (y : Fin (n + 1) → ℂ) {l j : Fin (n + 1)}
    (hlj : l ≠ j) : (gaps y l).eval (-y j) = 0 := by
  rw [gaps, eval_prod]
  exact Finset.prod_eq_zero (mem_erase.mpr ⟨hlj.symm, mem_univ j⟩) (by simp)

/- At `-y j` only the `j` terms can survive, and their coefficients cancel. -/
private theorem rowPoly_neg_y {n : ℕ} (y a b c : Fin (n + 1) → ℂ) (ha : ∀ j, a j = b j * c j)
    (j : Fin (n + 1)) : (rowPoly y a b c).eval (-y j) = 0 := by
  have isolate (f : Fin (n + 1) → ℂ → ℂ) (hf : ∀ i, f i 0 = 0) :
      (∑ i, f i ((gaps y i).eval (-y j))) = f j ((gaps y j).eval (-y j)) := by
    apply sum_eq_single_of_mem j (mem_univ j)
    intro i _ hij
    rw [gaps_eval_neg_of_ne y hij, hf]
  simp only [rowPoly, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow]
  rw [isolate (fun i z ↦ a i * z ^ 2) (by simp), isolate (fun i z ↦ b i * z) (by simp),
    isolate (fun i z ↦ c i * z) (by simp), ha j]
  ring

/- A repeated row or column parameter makes both determinants vanish, even at a zero denominator. -/
private theorem noninjective_vanish {n : ℕ} (x y : Fin n → ℂ)
    (h : ¬ Function.Injective x ∨ ¬ Function.Injective y) :
    (sq (cauchy x y)).det = (cauchy x y).det * (cauchy x y).permanent := by
  rcases h with hx | hy
  · obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hx
    have hr : cauchy x y i = cauchy x y j := funext fun k ↦ by simp [cauchy, heq]
    have hs : sq (cauchy x y) i = sq (cauchy x y) j :=
      funext fun k ↦ congrArg (fun z : ℂ ↦ z ^ 2) (congrFun hr k)
    rw [det_zero_of_row_eq hne hs, det_zero_of_row_eq hne hr, zero_mul]
  · obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hy
    have hc (k) : cauchy x y k i = cauchy x y k j := by simp [cauchy, heq]
    have hs (k) : sq (cauchy x y) k i = sq (cauchy x y) k j :=
      congrArg (fun z : ℂ ↦ z ^ 2) (hc k)
    rw [det_zero_of_column_eq hne hs, det_zero_of_column_eq hne hc, zero_mul]

end

section

variable {n : ℕ}

/- The row polynomial has natural degree at most `2 * n`, even if it vanishes. -/
private theorem natDegree_rowPoly_le (y a b c : Fin (n + 1) → ℂ) :
    (rowPoly y a b c).natDegree ≤ 2 * n := by
  have hgap (j : Fin (n + 1)) : (gaps y j).natDegree ≤ n := by
    calc
      (gaps y j).natDegree ≤ ∑ l ∈ univ.erase j, natDegree ((X : ℂ[X]) + C (y l)) :=
        natDegree_prod_le (univ.erase j) (fun l ↦ (X : ℂ[X]) + C (y l))
      _ = ∑ _l ∈ univ.erase j, 1 :=
        Finset.sum_congr rfl fun l _ ↦ natDegree_X_add_C (y l)
      _ = n := by simp
  have hsum (d : Fin (n + 1) → ℂ) : (∑ j, C (d j) * gaps y j).natDegree ≤ n :=
    natDegree_sum_le_of_forall_le _ _ fun j _ ↦ (natDegree_C_mul_le _ _).trans (hgap j)
  unfold rowPoly
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact natDegree_sum_le_of_forall_le _ _ fun j _ ↦
      (natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le 2 (hgap j))
  · simpa only [two_mul] using natDegree_mul_le_of_le (hsum b) (hsum c)

/- Vanishing on the last `n` row nodes and all `n + 1` negated column nodes determines
 the row polynomial, since these two families are disjoint. -/
private theorem rowPoly_zero (x y a b c : Fin (n + 1) → ℂ)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i + y j ≠ 0)
    (hrow : ∀ i : Fin n, (rowPoly y a b c).eval (x i.succ) = 0)
    (hcol : ∀ j, (rowPoly y a b c).eval (-y j) = 0) : rowPoly y a b c = 0 := by
  let nodes : Fin n ⊕ Fin (n + 1) → ℂ := Sum.elim (fun i ↦ x i.succ) (fun j ↦ -y j)
  have hinj : Function.Injective nodes :=
    Sum.elim_injective.mpr ⟨hx.comp (Fin.succ_injective n), fun _ _ h ↦ hy (neg_inj.mp h),
      fun i j h ↦ hxy i.succ j (eq_neg_iff_add_eq_zero.mp h)⟩
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
  · rintro (i | j)
    · exact hrow i
    · exact hcol j
  · simp only [Fintype.card_sum, Fintype.card_fin]
    have := natDegree_rowPoly_le y a b c
    omega

end

section

/- Evaluating at `x i` recovers the determinant–permanent difference for the matrix
with row zero replaced by row `i`, after clearing the squared row denominator. -/
private theorem rowPoly_at_x {n : ℕ} (x y : Fin (n + 1) → ℂ) (h : ∀ i j, x i + y j ≠ 0)
    (hperm : ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      M.permanent = ∑ j, M 0 j * (M.submatrix Fin.succ j.succAbove).permanent)
    (i : Fin (n + 1)) :
    (rowPoly y (fun j ↦ (-1 : ℂ) ^ j.val * (sq (minor x y j)).det)
      (fun j ↦ (-1 : ℂ) ^ j.val * (minor x y j).det)
      (fun j ↦ (minor x y j).permanent)).eval (x i) =
      (∏ l : Fin (n + 1), (x i + y l)) ^ 2 *
        (((sq (cauchy x y)).updateRow 0 ((sq (cauchy x y)) i)).det -
          ((cauchy x y).updateRow 0 ((cauchy x y) i)).det *
          ((cauchy x y).updateRow 0 ((cauchy x y) i)).permanent) := by
  classical
  let D := ∏ l : Fin (n + 1), (x i + y l)
  let r := cauchy x y i
  let M := (cauchy x y).updateRow 0 r
  let N := (sq (cauchy x y)).updateRow 0 ((sq (cauchy x y)) i)
  let a := fun j : Fin (n + 1) ↦ (-1 : ℂ) ^ j.val * (sq (minor x y j)).det
  let b := fun j : Fin (n + 1) ↦ (-1 : ℂ) ^ j.val * (minor x y j).det
  let c := fun j : Fin (n + 1) ↦ (minor x y j).permanent
  change (rowPoly y a b c).eval (x i) = D ^ 2 * (N.det - M.det * M.permanent)
  have hg (j : Fin (n + 1)) : (gaps y j).eval (x i) = D * r j := by
    simp only [gaps, eval_prod, eval_add, eval_X, eval_C]
    change _ = D * (x i + y j)⁻¹
    rw [← div_eq_mul_inv]
    exact (eq_div_iff (h i j)).2 (prod_erase_mul univ (fun l ↦ x i + y l) (mem_univ j))
  -- Deleting row zero removes the update, regardless of the row copied into it.
  have hminor (j : Fin (n + 1)) : M.submatrix Fin.succ j.succAbove = minor x y j := by
    ext k l
    simp [M, minor, submatrix_apply, Fin.succ_ne_zero]
  have hsminor (j : Fin (n + 1)) : N.submatrix Fin.succ j.succAbove = sq (minor x y j) := by
    ext k l
    simp [N, minor, sq, submatrix_apply, Fin.succ_ne_zero]
  have hrow : M 0 = r := by simp [M]
  have hsrow (j : Fin (n + 1)) : N 0 j = r j ^ 2 := by simp [N, sq, r]
  have hd : M.det = ∑ j, b j * r j := by
    rw [det_succ_row_zero M]
    apply sum_congr rfl
    intro j _
    rw [hminor, hrow]
    dsimp only [b]
    ring
  have hsd : N.det = ∑ j, a j * r j ^ 2 := by
    rw [det_succ_row_zero N]
    apply sum_congr rfl
    intro j _
    rw [hsminor, hsrow]
    dsimp only [a]
    ring
  have hp : M.permanent = ∑ j, c j * r j := by
    rw [hperm M]
    apply sum_congr rfl
    intro j _
    rw [hminor, hrow, mul_comm]
  have hlin (v : Fin (n + 1) → ℂ) :
      (∑ j, v j * (D * r j)) = D * ∑ j, v j * r j := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  have hquad : (∑ j, a j * (D * r j) ^ 2) = D ^ 2 * ∑ j, a j * r j ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  simp only [rowPoly, eval_sub, eval_mul, eval_finsetSum, eval_C, eval_pow, hg]
  rw [hquad, hlin b, hlin c, ← hsd, ← hd, ← hp]
  ring

end

private theorem borchardt_aux {n : ℕ} (x y : Fin n → ℂ) (h : ∀ i j, x i + y j ≠ 0) :
    (sq (cauchy x y)).det = (cauchy x y).det * (cauchy x y).permanent := by
  classical
  induction n with
  | zero => simp [Matrix.det_isEmpty, Matrix.permanent_isEmpty]
  | succ n ih =>
    by_cases hx : Function.Injective x
    · by_cases hy : Function.Injective y
      · let a (j : Fin (n + 1)) := (-1 : ℂ) ^ j.val * (sq (minor x y j)).det
        let b (j : Fin (n + 1)) := (-1 : ℂ) ^ j.val * (minor x y j).det
        let c (j : Fin (n + 1)) := (minor x y j).permanent
        let F := rowPoly y a b c
        have ha (j : Fin (n + 1)) : a j = b j * c j := by
          have hj := ih (x ∘ Fin.succ) (y ∘ j.succAbove) (fun i l ↦ h i.succ (j.succAbove l))
          change (sq (minor x y j)).det = (minor x y j).det * (minor x y j).permanent at hj
          simp only [a, b, c, hj, mul_assoc]
        have he (i : Fin (n + 1)) := rowPoly_at_x x y h permanent_succ_row_zero i
        have hf : F = 0 := by
          apply rowPoly_zero x y a b c hx hy h
          · intro i
            rw [he i.succ]
            simp only [Matrix.det_updateRow_eq_zero (Fin.succ_ne_zero i), zero_mul,
              sub_zero, mul_zero]
          · exact rowPoly_neg_y y a b c ha
        have hv := he 0
        change F.eval (x 0) = _ at hv
        rw [hf, Polynomial.eval_zero] at hv
        simp only [Matrix.updateRow_eq_self] at hv
        exact sub_eq_zero.mp ((mul_eq_zero.mp hv.symm).resolve_left
          (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ h 0 j)))
      · exact noninjective_vanish x y (Or.inr hy)
    · exact noninjective_vanish x y (Or.inl hx)

/-- **Borchardt’s determinant–permanent identity for a Cauchy matrix.**

Let $x_1,\ldots,x_n$ and $y_1,\ldots,y_n$ be complex numbers with $x_i+y_j\ne0$ for every
pair of indices. For the Cauchy matrix $M_{ij}=1/(x_i+y_j)$, the determinant of the entrywise
square $(M_{ij}^2)_{ij}$ equals $\det(M)\operatorname{per}(M)$. The row parameters may repeat,
as may the column parameters. There is no assumption that $M$ is invertible; at $n=0$ both
sides are one.

Source: M. Ishikawa, H. Kawamuko and S. Okada, *A Pfaffian–Hafnian Analogue of Borchardt’s
Identity*, The Electronic Journal of Combinatorics 12 (2005), no. 1, Note 9,
[DOI](https://doi.org/10.37236/1976), read in
[arXiv:math/0408364v3, (1) and (3), p. 1](https://arxiv.org/pdf/math/0408364v3#page=1).
The authors credit (3) to C. W. Borchardt [1], whose paper was not consulted. Equation (1)
identifies its prefactor as the Cauchy determinant. The repeated and empty cases are proved
here. -/
public theorem det_hadamard_self {n : ℕ} (x y : Fin n → ℂ) (h : ∀ i j, x i + y j ≠ 0) :
    let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ (x i + y j)⁻¹
    (M.hadamard M).det = M.det * M.permanent := by
  let M := cauchy x y
  have hs : M.hadamard M = sq M := by ext i j; simp [sq, Matrix.hadamard_apply, pow_two]
  change (M.hadamard M).det = M.det * M.permanent
  rw [hs]
  exact borchardt_aux x y h

end Matrix.Borchardt
