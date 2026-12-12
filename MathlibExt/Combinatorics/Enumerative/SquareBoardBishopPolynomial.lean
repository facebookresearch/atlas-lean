/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassasBishopsBlackEqQuasi
import MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassasBishopsWhiteEqQuasi
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! # The two parity constituents for bishops on the whole square board

The fixed-colour expansions of [E. G. Santos, Theorem 10, p. 10, (13)–(15)](https://cs.uwaterloo.ca/journals/JIS/VOL28/Santos/santos3.pdf#page=10)
combine by polynomial multiplication. Summing over distributions of the bishops between
colours gives the whole-board formula.
-/

namespace MetaMathlibExt

open Finset Polynomial

-- Split the board by colour, indexed by the number of *white* bishops.
private lemma byColor (m k : ℕ) : bishopsSquare m k =
    ∑ j ∈ range (k + 1), bishopsWhite m j * bishopsBlack m (k - j) := by
  rw [← sum_range_reflect (fun j ↦ bishopsWhite m j * bishopsBlack m (k - j)) (k + 1),
    bishopsSquare_eq_sum]
  apply sum_congr rfl; intro j hj
  have h := mem_range.mp hj
  rw [Nat.add_one_sub_one, show k - (k - j) = j by omega, mul_comm, bishopsWhite_eq_sum,
    bishopsBlack_eq_sum, sum_mul, Nat.cast_sub (by omega : j ≤ k)]
  simp only [sub_sub_eq_add_sub, sub_add_eq_add_sub]

private noncomputable def colorPoly (j : ℕ) (z : ℂ) : Polynomial ℂ :=
  ∑ i ∈ range (2 * j + 1), monomial i (bishopColorQuasiCoeff j i z)

private lemma color_coeff (j i : ℕ) (z : ℂ) :
    (colorPoly j z).coeff i = bishopColorQuasiCoeff j i z := by
  rw [colorPoly, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply, sum_ite_eq']
  split_ifs with h
  · rfl
  · have hi : 2 * j < i := by simpa using h
    simp [bishopColorQuasiCoeff, Icc_eq_empty_of_lt hi]

private lemma color_degree (j : ℕ) (z : ℂ) : (colorPoly j z).natDegree ≤ 2 * j := by
  apply natDegree_sum_le_of_forall_le; intro i hi
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp hi))

private noncomputable def squarePoly (k : ℕ) (z : ℂ) : Polynomial ℂ :=
  ∑ j ∈ range (k + 1), colorPoly j (-z) * colorPoly (k - j) z

private lemma square_degree (k : ℕ) (z : ℂ) : (squarePoly k z).natDegree ≤ 2 * k := by
  apply natDegree_sum_le_of_forall_le; intro j hj
  have h := mem_range.mp hj
  refine natDegree_mul_le.trans ((Nat.add_le_add (color_degree j (-z))
    (color_degree (k - j) z)).trans ?_)
  omega

private lemma square_coeff (k d : ℕ) (z : ℂ) : (squarePoly k z).coeff d =
    ∑ j ∈ range (k + 1), ∑ i ∈ range (d + 1),
      bishopColorQuasiCoeff j i (-z) * bishopColorQuasiCoeff (k - j) (d - i) z := by
  simp only [squarePoly, finsetSum_coeff, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    color_coeff]

private lemma eval_square (m k : ℕ) : (bishopsSquare m k : ℂ) =
    (squarePoly k ((m % 2 : ℕ) : ℂ)).eval (m : ℂ) := by
  rw [byColor, Nat.cast_sum, squarePoly, eval_finsetSum]
  apply sum_congr rfl; intro j _
  rw [Nat.cast_mul, bishopsWhite_eq_quasi, bishopsBlack_eq_quasi, eval_mul]
  simp only [colorPoly, eval_finsetSum, eval_monomial]

/-- **Quasi-polynomial formula for bishops on a square board.** Write $B_S(m, k)$ for the number of
placements of $k$ nonattacking bishops on the $m \times m$ board $[1, m]^2$,
$\pi(m) \in \lbrace 0, 1 \rbrace$ for the remainder of $m$ modulo $2$, and
$c_{k,d}(z) \in \mathbb{C}$ for the constituent coefficient of the bishop colour quasi-polynomials
(defined for natural $k, d$ and complex $z$). For all natural numbers $m$ and $k$, as complex
numbers,

$$
B_S(m, k) = \sum_{d=0}^{2k} \Biggl( \sum_{j=0}^{k} \sum_{i=0}^{d}
c_{j,i}\bigl(-\pi(m)\bigr)\, c_{k-j,\,d-i}\bigl(\pi(m)\bigr) \Biggr) m^d.
$$

The factors $c_{j,i}(-\pi(m))$ and $c_{k-j,d-i}(\pi(m))$ are the coefficients of the corresponding
quasi-polynomial formulas for bishops on the white and on the black squares.

Source: Eder G. Santos, *Counting Nonattacking Chess Piece Placements: Bishops and Anassas*,
Journal of Integer Sequences 28 (2025), Article 25.8.6, Theorem 10 (`jis-2025-25.8.6-thm-10`). -/
public theorem bishopsSquare_eq_quasi (m k : ℕ) :
    (bishopsSquare m k : ℂ) =
      ∑ d ∈ range (2 * k + 1),
        (∑ j ∈ range (k + 1), ∑ i ∈ range (d + 1),
          bishopColorQuasiCoeff j i (-((m % 2 : ℕ) : ℂ)) *
            bishopColorQuasiCoeff (k - j) (d - i) ((m % 2 : ℕ) : ℂ)) * (m : ℂ) ^ d := by
  rw [eval_square, eval_eq_sum_range' (Nat.lt_succ_of_le (square_degree k _))]
  simp only [square_coeff]

end MetaMathlibExt
