/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace MathlibExt.Combinatorics.AlternatingSignMatrix

open Matrix Polynomial
open scoped BigOperators

/-!
# A Cauchy-type determinant at a cube root of unity

The alternant with exponents `0, 1, 3, 4, …, 3n - 3, 3n - 2` in the `2n` variables
`x₁, …, xₙ, y₁, …, yₙ` equals, up to sign, an `n × n` determinant whose entries are
`(xᵢ - yⱼ) ∏_{k ≠ j} (xᵢ³ - yₖ³)` (after Okada 2006).

## Proof sketch

Let `e_{m,j}` be the coefficients of `∏_{k ≠ j} (T - yₖ³)`. Multiplying the alternant on
the right by the block matrix `[[(-yⱼ e_{m,j}), 0], [(e_{m,j}), 1]]` gives the block upper
triangular matrix `[[Q, X₁], [0, W₁]]`, where `Q` is the Cauchy-type matrix and `W₁` is a
rescaled Vandermonde matrix in the `yⱼ³`. Comparing determinants, and using that the
Vandermonde matrix times `(e_{m,j})` is diagonal, gives the identity times a nonzero
polynomial factor over an arbitrary commutative ring. Specializing to a polynomial ring and
cancelling that factor, then evaluating, gives the result.

## References

* S. Okada, *Enumeration of symmetry classes of alternating sign matrices and characters of
  classical groups*, J. Algebraic Combin. 23 (2006), 43–69.
-/

/-- The coefficient of `T ^ m` in `∏_{k ≠ j} (T - yₖ³)`. -/
private noncomputable def okadaCoeff {R : Type*} [CommRing R] {n : ℕ} (y : Fin n → R)
    (m j : Fin n) : R :=
  (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (y k ^ 3))).coeff (m : ℕ)

private lemma okada_sum_coeff {R : Type*} [CommRing R] {n : ℕ} (y : Fin n → R) (j : Fin n)
    (t : R) :
    ∑ m : Fin n, okadaCoeff y m j * t ^ (m : ℕ) = ∏ k ∈ Finset.univ.erase j, (t - y k ^ 3) := by
  have hdeg : (∏ k ∈ Finset.univ.erase j,
      (Polynomial.X - Polynomial.C (y k ^ 3))).natDegree < n := by
    refine lt_of_le_of_lt (Polynomial.natDegree_prod_le _ _) ?_
    refine lt_of_le_of_lt (Finset.sum_le_sum (g := fun _ => 1) fun k _ => by
      apply Polynomial.natDegree_X_sub_C_le) ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
    have := j.2
    omega
  refine (Fin.sum_univ_eq_sum_range (fun m => (∏ k ∈ Finset.univ.erase j,
    (Polynomial.X - Polynomial.C (y k ^ 3))).coeff m * t ^ m) n).trans ?_
  rw [← Polynomial.eval_eq_sum_range' hdeg t, Polynomial.eval_prod]
  simp

/-- The product of all `z j - z k` with `j ≠ k` is a sign times the squared Vandermonde. -/
private lemma okada_offdiag_prod {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R) :
    ∏ j, ∏ k ∈ Finset.univ.erase j, (z j - z k) =
      (∏ j : Fin n, (-1 : R) ^ (Finset.Ioi j).card) *
        (∏ i, ∏ j ∈ Finset.Ioi i, (z j - z i)) ^ 2 := by
  have hsplit : ∀ j : Fin n, Finset.univ.erase j = Finset.Ioi j ∪ Finset.Iio j := by
    intro j
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Ioi,
      Finset.mem_Iio]
    constructor
    · intro h
      rcases lt_or_gt_of_ne h with h | h
      · exact Or.inr h
      · exact Or.inl h
    · rintro (h | h)
      · exact ne_of_gt h
      · exact ne_of_lt h
  have hdisj : ∀ j : Fin n, Disjoint (Finset.Ioi j) (Finset.Iio j) := fun j =>
    Finset.disjoint_left.2 fun k h1 h2 => lt_asymm (Finset.mem_Ioi.1 h1) (Finset.mem_Iio.1 h2)
  calc ∏ j, ∏ k ∈ Finset.univ.erase j, (z j - z k)
      = ∏ j, ((∏ k ∈ Finset.Ioi j, (z j - z k)) * ∏ k ∈ Finset.Iio j, (z j - z k)) :=
        Finset.prod_congr rfl fun j _ => by rw [hsplit j, Finset.prod_union (hdisj j)]
    _ = (∏ j, ∏ k ∈ Finset.Ioi j, (z j - z k)) * ∏ j, ∏ k ∈ Finset.Iio j, (z j - z k) :=
        Finset.prod_mul_distrib
    _ = (∏ j, ((-1 : R) ^ (Finset.Ioi j).card * ∏ k ∈ Finset.Ioi j, (z k - z j))) *
          ∏ k, ∏ j ∈ Finset.Ioi k, (z j - z k) := by
        congr 1
        · refine Finset.prod_congr rfl fun j _ => ?_
          rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun k _ => by ring
        · exact Finset.prod_comm' fun j k => by
            simp only [Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and, and_true]
    _ = _ := by rw [Finset.prod_mul_distrib]; ring

/-- The determinant identity of `det_fromBlocks_pow_three`, multiplied by the factor
`(∏ yⱼ) * V(y³)²`, over an arbitrary commutative ring. -/
private lemma okada_core {R : Type*} [CommRing R] {n : ℕ} (x y : Fin n → R) :
    (fromBlocks (of fun (i m : Fin n) => x i ^ (3 * (m : ℕ)))
        (of fun (i m : Fin n) => x i ^ (3 * (m : ℕ) + 1))
        (of fun (j m : Fin n) => y j ^ (3 * (m : ℕ)))
        (of fun (j m : Fin n) => y j ^ (3 * (m : ℕ) + 1))).det *
      ((-1) ^ (n + ∑ j : Fin n, (Finset.Ioi j).card) *
        ((∏ j, y j) * (vandermonde fun j => y j ^ 3).det ^ 2)) =
    (of fun i j : Fin n => (x i - y j) * ∏ k ∈ Finset.univ.erase j, (x i ^ 3 - y k ^ 3)).det *
      ((∏ j, y j) * (vandermonde fun j => y j ^ 3).det ^ 2) := by
  set X0 : Matrix (Fin n) (Fin n) R := of fun i m => x i ^ (3 * (m : ℕ)) with hX0
  set X1 : Matrix (Fin n) (Fin n) R := of fun i m => x i ^ (3 * (m : ℕ) + 1) with hX1
  set W0 : Matrix (Fin n) (Fin n) R := of fun j m => y j ^ (3 * (m : ℕ)) with hW0
  set W1 : Matrix (Fin n) (Fin n) R := of fun j m => y j ^ (3 * (m : ℕ) + 1) with hW1
  set Q : Matrix (Fin n) (Fin n) R :=
    of fun i j => (x i - y j) * ∏ k ∈ Finset.univ.erase j, (x i ^ 3 - y k ^ 3) with hQ
  set V : Matrix (Fin n) (Fin n) R := vandermonde fun j => y j ^ 3 with hV
  set E : Matrix (Fin n) (Fin n) R := of fun m j => okadaCoeff y m j with hE
  set Y0 : Matrix (Fin n) (Fin n) R := of fun m j => -y j * okadaCoeff y m j with hY0
  have hrow : ∀ (t : R) (j : Fin n),
      ∑ m : Fin n, (t ^ (3 * (m : ℕ)) * (-y j * okadaCoeff y m j) +
        t ^ (3 * (m : ℕ) + 1) * okadaCoeff y m j) =
      (t - y j) * ∏ k ∈ Finset.univ.erase j, (t ^ 3 - y k ^ 3) := by
    intro t j
    rw [← okada_sum_coeff y j (t ^ 3), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hXY : X0 * Y0 + X1 * E = Q := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    simp only [hX0, hX1, hY0, hE, hQ, of_apply]
    exact hrow (x i) j
  have hWY : W0 * Y0 + W1 * E = 0 := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib,
      Matrix.zero_apply]
    simp only [hW0, hW1, hY0, hE, of_apply]
    rw [hrow (y i) j]
    by_cases hij : i = j
    · rw [hij, sub_self, zero_mul]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩) (sub_self _),
        mul_zero]
  have hY0' : Y0 = E * diagonal fun j => -y j := by
    ext m j
    rw [mul_diagonal, hY0, hE, of_apply, of_apply]
    ring
  have hW1' : W1 = diagonal y * V := by
    ext j m
    rw [diagonal_mul, hW1, hV, of_apply, vandermonde_apply]
    ring
  have hW0' : W0 = V := by
    ext j m
    rw [hW0, hV, of_apply, vandermonde_apply, pow_mul]
  have hVE : V * E = diagonal fun j => ∏ k ∈ Finset.univ.erase j, (y j ^ 3 - y k ^ 3) := by
    ext i j
    rw [Matrix.mul_apply, diagonal_apply]
    simp only [hV, hE, vandermonde_apply, of_apply]
    rw [show (∑ m : Fin n, (y i ^ 3) ^ (m : ℕ) * okadaCoeff y m j) =
        ∑ m : Fin n, okadaCoeff y m j * (y i ^ 3) ^ (m : ℕ) from
          Finset.sum_congr rfl fun _ _ => mul_comm _ _, okada_sum_coeff]
    split_ifs with hij
    · rw [hij]
    · exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩) (sub_self _)
  have hAB : fromBlocks X0 X1 W0 W1 * fromBlocks Y0 0 E 1 = fromBlocks Q X1 0 W1 := by
    rw [fromBlocks_multiply, hXY, hWY]
    simp
  have hdetB : (fromBlocks Y0 0 E 1).det = E.det * ∏ j, -y j := by
    rw [det_fromBlocks_zero₁₂, det_one, mul_one, hY0', det_mul, det_diagonal]
  have hdetW1 : W1.det = (∏ j, y j) * V.det := by
    rw [hW1', det_mul, det_diagonal]
  have hdet := congrArg det hAB
  rw [det_mul, det_fromBlocks_zero₂₁, hdetB, hdetW1] at hdet
  have hVE' : V.det * E.det = ∏ j, ∏ k ∈ Finset.univ.erase j, (y j ^ 3 - y k ^ 3) := by
    rw [← det_mul, hVE, det_diagonal]
  have hD : ∏ j, ∏ k ∈ Finset.univ.erase j, (y j ^ 3 - y k ^ 3) =
      (∏ j : Fin n, (-1 : R) ^ (Finset.Ioi j).card) * V.det ^ 2 := by
    rw [hV, det_vandermonde]
    exact okada_offdiag_prod fun j => y j ^ 3
  have hneg : ∏ j, -y j = (-1) ^ n * ∏ j, y j := by
    have h : ∀ j, -y j = (-1) * y j := fun j => by ring
    simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [pow_add, ← Finset.prod_pow_eq_pow_sum]
  linear_combination V.det * hdet - (fromBlocks X0 X1 W0 W1).det * (∏ j, -y j) * hVE' -
    (fromBlocks X0 X1 W0 W1).det * (∏ j, -y j) * hD -
    (fromBlocks X0 X1 W0 W1).det * (∏ j : Fin n, (-1 : R) ^ (Finset.Ioi j).card) * V.det ^ 2 * hneg

/-- **Alternant with exponents congruent to 0 or 1 modulo 3.** For an integral domain $K$ and
$x, y \in K^n$, there is $\varepsilon \in \{1, -1\}$ such that
$$\det \begin{pmatrix} \big(x_i^{3m}\big)_{i, m} & \big(x_i^{3m+1}\big)_{i, m} \\
  \big(y_j^{3m}\big)_{j, m} & \big(y_j^{3m+1}\big)_{j, m} \end{pmatrix}
  = \varepsilon \det \Big((x_i - y_j) \prod_{k \ne j} (x_i^3 - y_k^3)\Big)_{i, j},$$
where the left side is the $2n \times 2n$ block matrix whose four blocks are indexed by
$i, j, m \in \{0, \dots, n-1\}$.

Source: after S. Okada, *Enumeration of symmetry classes of alternating sign matrices and
characters of classical groups*, J. Algebraic Combin. 23 (2006), 43–69. -/
theorem det_fromBlocks_pow_three {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    (x y : Fin n → K) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧
      (Matrix.fromBlocks (Matrix.of fun (i m : Fin n) => x i ^ (3 * (m : ℕ)))
          (Matrix.of fun (i m : Fin n) => x i ^ (3 * (m : ℕ) + 1))
          (Matrix.of fun (j m : Fin n) => y j ^ (3 * (m : ℕ)))
          (Matrix.of fun (j m : Fin n) => y j ^ (3 * (m : ℕ) + 1))).det =
        ε * (Matrix.of fun i j : Fin n =>
          (x i - y j) * ∏ k ∈ Finset.univ.erase j, (x i ^ 3 - y k ^ 3)).det := by
  refine ⟨(-1) ^ (n + ∑ j : Fin n, (Finset.Ioi j).card), neg_one_pow_eq_or K _, ?_⟩
  have key := okada_core (fun i => (MvPolynomial.C (x i) : MvPolynomial (Fin n) K))
    MvPolynomial.X
  have hZ : (∏ j, (MvPolynomial.X j : MvPolynomial (Fin n) K)) *
      (vandermonde fun j => (MvPolynomial.X j : MvPolynomial (Fin n) K) ^ 3).det ^ 2 ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => MvPolynomial.X_ne_zero j)
      (pow_ne_zero 2 ?_)
    rw [det_vandermonde]
    refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj => ?_
    have hij : i < j := Finset.mem_Ioi.1 hj
    intro h
    have h' := congrArg (MvPolynomial.eval (Pi.single j (1 : K))) h
    simp [ne_of_lt hij] at h'
  have hR : (fromBlocks (of fun (i m : Fin n) =>
          (MvPolynomial.C (x i) : MvPolynomial (Fin n) K) ^ (3 * (m : ℕ)))
        (of fun (i m : Fin n) => (MvPolynomial.C (x i) : MvPolynomial (Fin n) K) ^
          (3 * (m : ℕ) + 1))
        (of fun (j m : Fin n) => (MvPolynomial.X j : MvPolynomial (Fin n) K) ^ (3 * (m : ℕ)))
        (of fun (j m : Fin n) => (MvPolynomial.X j : MvPolynomial (Fin n) K) ^
          (3 * (m : ℕ) + 1))).det * (-1) ^ (n + ∑ j : Fin n, (Finset.Ioi j).card) =
      (of fun i j : Fin n => ((MvPolynomial.C (x i) : MvPolynomial (Fin n) K) -
        MvPolynomial.X j) * ∏ k ∈ Finset.univ.erase j,
          ((MvPolynomial.C (x i) : MvPolynomial (Fin n) K) ^ 3 - MvPolynomial.X k ^ 3)).det :=
    mul_right_cancel₀ hZ (by linear_combination key)
  have h2 := congrArg (MvPolynomial.eval y) hR
  have hA : (MvPolynomial.eval y).mapMatrix
      (fromBlocks (of fun (i m : Fin n) => (MvPolynomial.C (x i) : MvPolynomial (Fin n) K) ^
          (3 * (m : ℕ)))
        (of fun (i m : Fin n) => (MvPolynomial.C (x i) : MvPolynomial (Fin n) K) ^
          (3 * (m : ℕ) + 1))
        (of fun (j m : Fin n) => (MvPolynomial.X j : MvPolynomial (Fin n) K) ^ (3 * (m : ℕ)))
        (of fun (j m : Fin n) => (MvPolynomial.X j : MvPolynomial (Fin n) K) ^
          (3 * (m : ℕ) + 1))) =
      Matrix.fromBlocks (Matrix.of fun (i m : Fin n) => x i ^ (3 * (m : ℕ)))
        (Matrix.of fun (i m : Fin n) => x i ^ (3 * (m : ℕ) + 1))
        (Matrix.of fun (j m : Fin n) => y j ^ (3 * (m : ℕ)))
        (Matrix.of fun (j m : Fin n) => y j ^ (3 * (m : ℕ) + 1)) := by
    ext (i | i) (m | m) <;> simp
  have hQ : (MvPolynomial.eval y).mapMatrix
      (of fun i j : Fin n => ((MvPolynomial.C (x i) : MvPolynomial (Fin n) K) -
        MvPolynomial.X j) * ∏ k ∈ Finset.univ.erase j,
          ((MvPolynomial.C (x i) : MvPolynomial (Fin n) K) ^ 3 - MvPolynomial.X k ^ 3)) =
      Matrix.of fun i j : Fin n =>
        (x i - y j) * ∏ k ∈ Finset.univ.erase j, (x i ^ 3 - y k ^ 3) := by
    ext i j
    simp [map_prod]
  simp only [map_mul, map_pow, map_neg, map_one, RingHom.map_det] at h2
  rw [hA, hQ] at h2
  have hs : ((-1 : K) ^ (n + ∑ j : Fin n, (Finset.Ioi j).card)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  linear_combination (-1 : K) ^ (n + ∑ j : Fin n, (Finset.Ioi j).card) * h2 -
    (Matrix.fromBlocks (Matrix.of fun (i m : Fin n) => x i ^ (3 * (m : ℕ)))
      (Matrix.of fun (i m : Fin n) => x i ^ (3 * (m : ℕ) + 1))
      (Matrix.of fun (j m : Fin n) => y j ^ (3 * (m : ℕ)))
      (Matrix.of fun (j m : Fin n) => y j ^ (3 * (m : ℕ) + 1))).det * hs

end MathlibExt.Combinatorics.AlternatingSignMatrix
