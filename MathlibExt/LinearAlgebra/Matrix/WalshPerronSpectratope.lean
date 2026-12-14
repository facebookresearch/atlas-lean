/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic

/-! # The Walsh Perron spectracone and its normalized slice

Rows and columns are numbered by their binary words, with the constant character first.
The entries of a Walsh-diagonalized matrix are translates of one vector. Reading its first
row therefore decides entrywise nonnegativity and gives the coefficients in the row cone.
-/

public noncomputable section
namespace Matrix.WalshPerron
open Matrix Finset
open scoped Matrix BigOperators

private abbrev Idx (n : ℕ) := Fin (2 ^ n)
private abbrev bit {n} (i : Idx n) (k : Fin n) := (BitVec.ofFin i).getLsbD k.val
private abbrev addWord {n} (i j : Idx n) := (BitVec.ofFin i ^^^ BitVec.ofFin j).toFin
private abbrev sign (p q : Bool) : ℝ := if p && q then -1 else 1

/-- **Walsh matrix of order $2^n$.** Number the rows and columns by $n$-bit words in
binary order. The entry at $(i,j)$ is $(-1)$ raised to the number of common set bits of
$i$ and $j$, equivalently the product of the individual bit signs. The row and column at
zero consist of ones; at $n=0$ this is the one-by-one matrix $[1]$.

Source: C. R. Johnson and P. Paparella, *Perron Spectratopes and the Real Nonnegative
Inverse Eigenvalue Problem*, Linear Algebra Appl. 493 (2016), 281–300,
DOI: 10.1016/j.laa.2015.11.033, read in [arXiv:1508.07400v2](https://arxiv.org/pdf/1508.07400v2),
§5, (5.1), p. 12. The binary-character form of (5.1) is defined here. -/
@[expose] def walsh (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  of fun i j ↦ ∏ k : Fin n, if (BitVec.ofFin i).getLsbD k.val && (BitVec.ofFin j).getLsbD k.val
    then (-1 : ℝ) else 1

private lemma symm {n} (i j : Idx n) : walsh n i j = walsh n j i := by
  unfold walsh; simp only [of_apply]; apply prod_congr rfl; intro k _; rw [Bool.and_comm]

private lemma zero_col {n} (i : Idx n) : walsh n i 0 = 1 := by
  simp [walsh]

private lemma char_add {n} (i j k : Idx n) :
    walsh n i (addWord j k) = walsh n i j * walsh n i k := by
  change (∏ t : Fin n, sign (bit i t) ((BitVec.ofFin j ^^^ BitVec.ofFin k).getLsbD t.val)) = _
  change _ = (∏ t : Fin n, sign (bit i t) (bit j t)) * ∏ t : Fin n, sign (bit i t) (bit k t)
  rw [← prod_mul_distrib]; apply prod_congr rfl; intro t _; rw [BitVec.getLsbD_xor]
  change sign (bit i t) (bit j t ^^ bit k t) = sign (bit i t) (bit j t) * sign (bit i t) (bit k t)
  cases bit i t <;> cases bit j t <;> cases bit k t <;> norm_num [sign]

private def translate {n} (a : Idx n) : Equiv.Perm (Idx n) where
  toFun i := addWord i a
  invFun i := addWord i a
  left_inv i := by
    change ((BitVec.ofFin i ^^^ BitVec.ofFin a) ^^^ BitVec.ofFin a).toFin = i
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  right_inv i := by
    change ((BitVec.ofFin i ^^^ BitVec.ofFin a) ^^^ BitVec.ofFin a).toFin = i
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private lemma char_flip {n} (i : Idx n) (t : Fin n) :
    walsh n i (BitVec.twoPow n t.val).toFin = if bit i t then -1 else 1 := by
  change (∏ k : Fin n, sign (bit i k) ((BitVec.twoPow n t.val).getLsbD k.val)) = _
  rw [prod_eq_single t]
  · simp [sign, t.isLt]
  · intro j _ ne; simp [sign, Fin.val_ne_of_ne ne]
  · simp

private lemma square (n : ℕ) : walsh n * walsh n = (2 : ℝ) ^ n • 1 := by
  apply Matrix.ext; intro i j; rw [Matrix.mul_apply]
  by_cases eq : i = j
  · subst j; have each (k : Idx n) : walsh n i k * walsh n k i = 1 := by
      rw [symm k i, ← char_add]; change walsh n i ((BitVec.ofFin k ^^^ BitVec.ofFin k).toFin) = 1
      rw [BitVec.xor_self]; exact zero_col i
    simp [each]
  · have diff : ∃ t : Fin n, bit i t ≠ bit j t := by
      by_contra! h; apply eq
      apply congrArg BitVec.toFin (a₁ := BitVec.ofFin i) (a₂ := BitVec.ofFin j)
      apply BitVec.eq_of_getLsbD_eq; intro k hk; exact h ⟨k, hk⟩
    obtain ⟨t, ht⟩ := diff
    let a := (BitVec.twoPow n t.val).toFin
    have fl : walsh n i a * walsh n j a = -1 := by
      rw [char_flip, char_flip]; cases e : bit i t <;> cases f : bit j t <;> simp_all
    let f (k : Idx n) := walsh n i k * walsh n k j
    have neg (k) : f (translate a k) = -f k := by
      change walsh n i (addWord k a) * walsh n (addWord k a) j = _
      rw [symm _ j, char_add, char_add]; unfold f; rw [symm k j]
      linear_combination (walsh n i k * walsh n j k) * fl
    have e := Equiv.sum_comp (translate a) f; simp_rw [neg] at e; rw [sum_neg_distrib] at e
    change (∑ k, f k) = _; simp [eq]; linarith

private lemma invWalsh (n : ℕ) : (walsh n)⁻¹ = ((2 : ℝ) ^ n)⁻¹ • walsh n := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, square, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- **Entry formula for Walsh diagonalization.** The $(i,j)$ entry of $H D_v H^{-1}$
is $2^{-n}(Hv)_{i\mathbin{\mathrm{xor}}j}$. Thus every row is a dyadic translate of its
first row. This holds for arbitrary real diagonal data, without a sign or ordering condition.

Source: C. R. Johnson and P. Paparella, *Perron Spectratopes and the Real Nonnegative
Inverse Eigenvalue Problem*, Linear Algebra Appl. 493 (2016), 281–300,
DOI: 10.1016/j.laa.2015.11.033, read in [arXiv:1508.07400v2](https://arxiv.org/pdf/1508.07400v2),
Proposition 5.1(vii), p. 13, proof of Theorem 5.2, p. 14, and the permutation-row formula
and order-eight example on p. 15. The XOR form of these row permutations is derived here. -/
theorem diagonalization_apply {n} (v : Fin (2 ^ n) → ℝ) (i j : Fin (2 ^ n)) :
    (walsh n * diagonal v * (walsh n)⁻¹) i j =
      ((2 : ℝ) ^ n)⁻¹ * (walsh n *ᵥ v) (BitVec.ofFin i ^^^ BitVec.ofFin j).toFin := by
  rw [invWalsh, Matrix.mul_smul, Matrix.smul_apply]; change _ * _ = _ * _; congr 1
  rw [Matrix.mul_apply]; change _ = ∑ k, walsh n (addWord i j) k * v k
  apply sum_congr rfl; intro k _; rw [mul_diagonal, symm (addWord i j) k, char_add, symm k i]; ring

/-- **Walsh-transform test for a nonnegative realization.** The matrix $H D_v H^{-1}$ is
entrywise nonnegative exactly when the Walsh transform $Hv$ is nonnegative at every index.
No ordering of the entries of $v$ is needed.

Source: C. R. Johnson and P. Paparella, *Perron Spectratopes and the Real Nonnegative
Inverse Eigenvalue Problem*, Linear Algebra Appl. 493 (2016), 281–300,
DOI: 10.1016/j.laa.2015.11.033, read in [arXiv:1508.07400v2](https://arxiv.org/pdf/1508.07400v2),
Corollary 5.3 and the proof of Theorem 5.2, p. 14. The corollary assumes ordered entries;
the version for every real list in the original Walsh order is proved here. -/
theorem nonnegative_iff_walsh_nonnegative {n} (v : Fin (2 ^ n) → ℝ) :
    (∀ i j, 0 ≤ (walsh n * diagonal v * (walsh n)⁻¹) i j) ↔ ∀ k, 0 ≤ (walsh n *ᵥ v) k := by
  simp_rw [diagonalization_apply, mul_nonneg_iff_of_pos_left (by positivity : 0 < ((2 : ℝ) ^ n)⁻¹)]
  constructor
  · intro h k; have e := h k 0
    change 0 ≤ (walsh n *ᵥ v) (BitVec.ofFin k ^^^ (0 : BitVec n)).toFin at e
    simpa using e
  · exact fun h i j ↦ h _

private lemma invV {n} (v : Idx n → ℝ) : walsh n *ᵥ (walsh n *ᵥ v) = (2 : ℝ) ^ n • v := by
  rw [mulVec_mulVec, square, smul_mulVec, one_mulVec]

private lemma coeffs {n} (w : Idx n → ℝ) : (∑ i, w i • walsh n i) = walsh n *ᵥ w := by
  funext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  apply sum_congr rfl; intro k _; rw [symm k j, mul_comm]

/-- **Perron spectracone of the Walsh matrix.** A real diagonal list $v$ gives an
entrywise nonnegative matrix $H D_v H^{-1}$ if and only if it is a nonnegative linear
combination of the rows of $H$. Its coefficients are $2^{-n}Hv$.

Source: C. R. Johnson and P. Paparella, *Perron Spectratopes and the Real Nonnegative
Inverse Eigenvalue Problem*, Linear Algebra Appl. 493 (2016), 281–300,
DOI: 10.1016/j.laa.2015.11.033, read in [arXiv:1508.07400v2](https://arxiv.org/pdf/1508.07400v2),
Theorem 5.2 and Corollary 5.3, p. 14. -/
theorem nonnegative_iff_row_cone {n} (v : Fin (2 ^ n) → ℝ) :
    (∀ i j, 0 ≤ (walsh n * diagonal v * (walsh n)⁻¹) i j) ↔
      ∃ w : Fin (2 ^ n) → ℝ, (∀ i, 0 ≤ w i) ∧ v = ∑ i, w i • walsh n i := by
  rw [nonnegative_iff_walsh_nonnegative]; constructor
  · intro h; refine ⟨((2 : ℝ) ^ n)⁻¹ • (walsh n *ᵥ v), fun i ↦ mul_nonneg (by positivity) (h i), ?_⟩
    rw [coeffs, mulVec_smul, invV, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  · rintro ⟨w, pos, rfl⟩; rw [coeffs, invV]; exact fun i ↦ mul_nonneg (by positivity) (pos i)

/-- **Perron spectratope of the Walsh matrix.** Among the real diagonal lists giving
an entrywise nonnegative matrix $H D_v H^{-1}$, those with zeroth coordinate one are
precisely the convex hull of the Walsh rows. This includes the singleton at $n=0$.

Source: C. R. Johnson and P. Paparella, *Perron Spectratopes and the Real Nonnegative
Inverse Eigenvalue Problem*, Linear Algebra Appl. 493 (2016), 281–300,
DOI: 10.1016/j.laa.2015.11.033, read in [arXiv:1508.07400v2](https://arxiv.org/pdf/1508.07400v2),
Corollary 5.4, p. 15. -/
theorem normalized_iff_mem_convexHull {n} (v : Fin (2 ^ n) → ℝ) :
    ((∀ i j, 0 ≤ (walsh n * diagonal v * (walsh n)⁻¹) i j) ∧ v 0 = 1) ↔
      v ∈ convexHull ℝ (Set.range (walsh n)) := by
  rw [nonnegative_iff_row_cone,
    convexHull_range_eq_exists_affineCombination (R := ℝ) (fun i ↦ walsh n i)]
  constructor
  · rintro ⟨⟨w, pos, rfl⟩, one⟩
    have total : ∑ i, w i = 1 := by simpa [Finset.sum_apply, zero_col] using one
    exact ⟨univ, w, fun i _ ↦ pos i, total, affineCombination_eq_linear_combination _ _ _ total⟩
  · rintro ⟨s, w, pos, total, e⟩
    rw [affineCombination_eq_linear_combination _ _ _ total] at e
    have extend : (∑ i, (if i ∈ s then w i else 0) • walsh n i) = v := by
      simpa [ite_smul, sum_ite_mem, Finset.inter_eq_right.mpr (subset_univ s)] using e
    refine ⟨⟨fun i ↦ if i ∈ s then w i else 0, fun i ↦ ?_, extend.symm⟩, ?_⟩
    · change 0 ≤ if i ∈ s then w i else 0; split_ifs with h
      · exact pos _ h
      · exact le_rfl
    · rw [← e]; simpa [Finset.sum_apply, zero_col] using total

end Matrix.WalshPerron
