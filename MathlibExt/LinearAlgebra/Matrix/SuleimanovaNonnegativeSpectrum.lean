/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Suleimanova's nonnegative inverse eigenvalue theorem

A real list with nonnegative sum and strictly negative entries after the first is the spectrum
of an entrywise nonnegative matrix. The construction below realizes the entire characteristic
polynomial; entries in the list need not be distinct.
-/

open Polynomial Finset

namespace Matrix

/-- **Explicit matrix for the Suleimanova spectrum.**

Index a real list by $0,\ldots,n$ and write $s=\sum_i\lambda_i$. The first row is
$(s,-\lambda_1,\ldots,-\lambda_n)$. Each later row $i$ has first entry $s-\lambda_i$, diagonal
entry zero, and entry $-\lambda_j$ in the other columns $j>0$.

Source: A. I. Julio and R. L. Soto, *The role of certain Brauer and Rado results in the
nonnegative inverse spectral problems*, Electronic Journal of Linear Algebra 36 (2020), 484–502
([DOI](https://doi.org/10.13001/ela.2020.4935)), read in
[arXiv:2003.08722v1](https://arxiv.org/pdf/2003.08722v1#page=11). Julio and Soto state the
realizability result in Theorem 4.1, p. 11, credit Suleimanova [44], and point to Soto [29]
for a proof using Brauer’s theorem. The explicit matrix and block calculation are supplied here.
Neither [44] nor [29] was consulted. -/
@[expose] public noncomputable def suleimanovaMatrix {n : ℕ} (l : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  let s := l 0 + ∑ i : Fin n, l i.succ
  Matrix.of <| Fin.cases (Fin.cases s fun j ↦ -l j.succ)
    (fun i ↦ Fin.cases (s - l i.succ) fun j ↦ if i = j then 0 else -l j.succ)

private noncomputable def blockWitness {n : ℕ} (r : ℝ) (l : Fin n → ℝ) :
    Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
  let s := r + ∑ i, l i
  fromBlocks (of fun _ _ => s) (of fun _ j => -l j)
    (of fun i _ => s - l i) (of fun i j => if i = j then 0 else -l j)

private lemma charpoly_blockWitness {n : ℕ} (r : ℝ) (l : Fin n → ℝ) :
    (blockWitness r l).charpoly = (X - C r) * ∏ i, (X - C (l i)) := by
  let s := r + ∑ i, l i
  let row : Matrix Unit (Fin n) ℝ := of fun _ j => -l j
  let col : Matrix (Fin n) Unit ℝ := of fun _ _ => 1
  let p := fromBlocks (1 : Matrix Unit Unit ℝ) 0 col (1 : Matrix (Fin n) (Fin n) ℝ)
  let b := fromBlocks (of fun _ _ : Unit => s) row (of fun i _ => -l i) (diagonal l)
  have hpb : blockWitness r l = p * b := by
    simp only [blockWitness, fromBlocks_multiply, one_mul, Matrix.zero_mul, add_zero,
      Matrix.one_mul, fromBlocks_inj, true_and, p, b, s, row]
    constructor
    · ext i u
      simp [col, Matrix.mul_apply, sub_eq_add_neg]
    · ext i j
      by_cases h : i = j <;> simp [col, Matrix.mul_apply, h]
  have hbp : b * p = fromBlocks (diagonal fun _ : Unit => r) row 0 (diagonal l) := by
    simp only [fromBlocks_multiply, mul_one, Matrix.mul_zero, Matrix.mul_one, zero_add,
      fromBlocks_inj, and_true, true_and, b, p]
    constructor
    · ext u v
      simp [s, row, col, Matrix.mul_apply, Finset.sum_neg_distrib]
    · ext i u
      simp [col]
  rw [hpb, charpoly_mul_comm, hbp, charpoly_fromBlocks_zero₂₁, charpoly_diagonal,
    charpoly_diagonal]
  simp

private def blockIndex {n : ℕ} : (Unit ⊕ Fin n) ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (.inl ()) Sum.inr
  left_inv x := by cases x <;> rfl
  right_inv x := by induction x using Fin.cases <;> rfl

private lemma suleimanova_charpoly {n : ℕ} (l : Fin (n + 1) → ℝ) :
    (suleimanovaMatrix l).charpoly = ∏ i, (X - C (l i)) := by
  let B := blockWitness (l 0) (fun i : Fin n ↦ l i.succ)
  have h : suleimanovaMatrix l = Matrix.reindex blockIndex blockIndex B := by
    ext i j
    induction i using Fin.cases <;> induction j using Fin.cases <;> rfl
  rw [h, charpoly_reindex]
  change (blockWitness (l 0) (fun i : Fin n ↦ l i.succ)).charpoly = _
  rw [charpoly_blockWitness, Fin.prod_univ_succ]

/-- **Suleimanova's realization theorem for an entrywise nonnegative real matrix.**

Let $\lambda_0,\ldots,\lambda_n$ be real, with $\lambda_i<0$ for each $i>0$ and
$\sum_i\lambda_i\ge0$. Let $s=\sum_i\lambda_i$ and form $A$ with first row
$(s,-\lambda_1,\ldots,-\lambda_n)$; in row $i>0$, replace its first entry by $s-\lambda_i$
and its $i$th entry by zero. Then $A$ has nonnegative entries and
characteristic polynomial $\prod_i(X-\lambda_i)$. This includes zero total sum and repeated
negative eigenvalues. It does not require the realizing matrix to be symmetric.

Source: A. I. Julio and R. L. Soto, *The role of certain Brauer and Rado results in the
nonnegative inverse spectral problems*, Electronic Journal of Linear Algebra 36 (2020), 484–502
([DOI](https://doi.org/10.13001/ela.2020.4935)), read in
[arXiv:2003.08722v1](https://arxiv.org/pdf/2003.08722v1#page=11). Julio and Soto state the
realizability result in Theorem 4.1, p. 11, credit Suleimanova [44], and point to Soto [29]
for a proof using Brauer’s theorem. The explicit matrix and block calculation are supplied here.
Neither [44] nor [29] was consulted. -/
public theorem suleimanova_nonnegative_spectrum {n : ℕ} (l : Fin (n + 1) → ℝ)
    (hneg : ∀ i : Fin n, l i.succ < 0) (hs : 0 ≤ ∑ i, l i) :
    (∀ i j, 0 ≤ suleimanovaMatrix l i j) ∧
      (suleimanovaMatrix l).charpoly = ∏ i, (X - C (l i)) := by
  refine ⟨?_, suleimanova_charpoly l⟩
  rw [Fin.sum_univ_succ] at hs
  intro i j
  induction i using Fin.cases <;> induction j using Fin.cases
  · exact hs
  · exact neg_nonneg.mpr (hneg _).le
  · exact sub_nonneg.mpr ((hneg _).le.trans hs)
  · rename_i i j
    change 0 ≤ if i = j then 0 else -l j.succ
    split_ifs <;> first | rfl | exact neg_nonneg.mpr (hneg _).le

end Matrix
