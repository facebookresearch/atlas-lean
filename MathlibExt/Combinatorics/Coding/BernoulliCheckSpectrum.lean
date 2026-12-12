/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Mul
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Expected weight spectrum of an independent Bernoulli check matrix

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.7, Exercise 11.15(2), pp. 230–231, asks for the expected
spectrum in the sparse Bernoulli ensemble. Here the finite formula is proved for any entry bias
and used for a first-moment existence criterion, without a row-weight guarantee.
-/

public section

namespace MathlibExt.Combinatorics.Coding.BernoulliCheckSpectrum

open Finset Matrix

private abbrev B := ZMod 2
private abbrev Word (n : ℕ) := Fin n → B
private def entry (p : ℝ) (b : B) := if b = 0 then 1 - p else p
private def rowMass {n : ℕ} (p : ℝ) (v : Word n) := ∏ j, entry p (v j)
private def mass {m n : ℕ} (p : ℝ) (H : Matrix (Fin m) (Fin n) B) := ∏ i, rowMass p (H i)

private theorem sum_bits (f : B → ℝ) : ∑ b, f b = f 0 + f 1 := Fin.sum_univ_two f

private theorem row_sum (p : ℝ) (n : ℕ) : ∑ v : Word n, rowMass p v = 1 := by
  rw [show (∑ v : Word n, rowMass p v) = ∏ _ : Fin n, ∑ b : B, entry p b from
    (Fintype.prod_sum (fun (_ : Fin n) b ↦ entry p b)).symm]
  have h : ∑ b : B, entry p b = 1 := by rw [sum_bits]; simp [entry]
  simp [h]

private theorem mass_sum (p : ℝ) (m n : ℕ) : ∑ H : Matrix (Fin m) (Fin n) B, mass p H = 1 := by
  rw [show (∑ H : Matrix (Fin m) (Fin n) B, mass p H) =
    ∏ _ : Fin m, ∑ v : Word n, rowMass p v from
      (Fintype.prod_sum (fun (_ : Fin m) v ↦ rowMass p v)).symm]
  simp [row_sum]

private theorem mass_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) B) : 0 ≤ mass p H := by
  refine prod_nonneg fun i _ ↦ prod_nonneg fun j _ ↦ ?_
  exact ite_nonneg (sub_nonneg.mpr hp.2) hp.1

/-- **Independent Bernoulli binary check matrix.** For natural row and column counts $m,n$ and
$0\le p\le1$, this PMF gives each binary matrix the product of its entry masses: $p$ for each
one and $1-p$ for each zero. Row and column sums are not fixed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.7, Exercise 11.15, pp. 230–231, specifies independent entries
of bias $c\ln(n)/n$. Here the matrix PMF is defined for every $0\le p\le1$ and arbitrary matrix
dimensions.
-/
noncomputable def matrixLaw (m n : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    PMF (Matrix (Fin m) (Fin n) (ZMod 2)) :=
  PMF.ofFintype (fun H ↦ ENNReal.ofReal (mass p H)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun H _ ↦ mass_nonneg hp H), mass_sum, ENNReal.ofReal_one])

private theorem law_real {m n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) (H : Matrix (Fin m) (Fin n) B) :
    (matrixLaw m n p hp H).toReal = mass p H := ENNReal.toReal_ofReal (mass_nonneg hp H)

private def sign (b : B) : ℝ := if b = 0 then 1 else -1

private theorem sign_add (a b : B) : sign (a + b) = sign a * sign b := by
  have casesBit : ∀ z : B, z = 0 ∨ z = 1 := by decide
  rcases casesBit a with rfl | rfl <;> rcases casesBit b with rfl | rfl <;> norm_num [sign]; decide

private theorem sign_dot {n : ℕ} (v x : Word n) : sign (v ⬝ᵥ x) = ∏ j, sign (v j * x j) := by
  suffices ∀ s : Finset (Fin n), sign (∑ j ∈ s, v j * x j) = ∏ j ∈ s, sign (v j * x j) from
    this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [sign]
  | insert j s hj ih => rw [sum_insert hj, prod_insert hj, sign_add, ih]

private theorem row_even {n : ℕ} (p : ℝ) (x : Word n) :
    (∑ v : Word n, if v ⬝ᵥ x = 0 then rowMass p v else 0) =
      (1 + (1 - 2 * p) ^ hammingNorm x) / 2 := by
  have hbit (a : B) : (∑ b : B, entry p b * sign (b * a)) = if a ≠ 0 then 1 - 2 * p else 1 := by
    have hb : ∀ z : B, z = 0 ∨ z = 1 := by decide
    rcases hb a with rfl | rfl <;> rw [sum_bits] <;> simp [entry, sign]; ring
  have hsign : (∑ v : Word n, rowMass p v * sign (v ⬝ᵥ x)) = (1 - 2 * p) ^ hammingNorm x := by
    simp only [rowMass, sign_dot, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun j b ↦ entry p b * sign (b * x j))]
    simp [hbit, prod_ite, hammingNorm]
  have hterm (v : Word n) : (if v ⬝ᵥ x = 0 then rowMass p v else 0) * 2 =
      rowMass p v + rowMass p v * sign (v ⬝ᵥ x) := by
    by_cases h : v ⬝ᵥ x = 0 <;> simp [sign, h]; ring
  apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
  rw [sum_mul, sum_congr rfl (fun v _ ↦ hterm v), sum_add_distrib, row_sum, hsign]

/-- **Probability of passing every parity check.** Fix a word $x$ of length $n$ and Hamming
weight $w$ over the binary field. With $m$ independent rows and independent Bernoulli entries
of parameter $p\in[0,1]$, the probability of syndrome zero is $((1+(1-2p)^w)/2)^m$. This is
a finite sum of the actual PMF over the event, using real masses.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.7, Exercise 11.15(2), pp. 230–231, asks for the mean weight
spectrum. Here the zero-syndrome probability is derived separately for each fixed word at
arbitrary Bernoulli bias. -/
theorem probability_mulVec_zero (m : ℕ) {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (x : Fin n → ZMod 2) :
    (∑ H : Matrix (Fin m) (Fin n) (ZMod 2) with H *ᵥ x = 0, (matrixLaw m n p hp H).toReal) =
      ((1 + (1 - 2 * p) ^ hammingNorm x) / 2) ^ m := by
  rw [sum_filter]
  simp only [law_real]
  have ht (H : Matrix (Fin m) (Fin n) B) : (if H *ᵥ x = 0 then mass p H else 0) =
      ∏ i, if H i ⬝ᵥ x = 0 then rowMass p (H i) else 0 := by
    by_cases h : H *ᵥ x = 0
    · have h0 (i : Fin m) : H i ⬝ᵥ x = 0 := congrFun h i
      simp [h, h0, mass]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      change H i ⬝ᵥ x ≠ 0 at hi
      rw [ite_eq_right h, prod_eq_zero (mem_univ i) (ite_eq_right hi)]
  simp_rw [ht]
  let f (_ : Fin m) (v : Word n) := if v ⬝ᵥ x = 0 then rowMass p v else 0
  change (∑ H : Fin m → Word n, ∏ i, f i (H i)) = _
  rw [← Fintype.prod_sum f]
  simp [f, row_even, div_pow]

private theorem count_weight (n w : ℕ) :
    (univ.filter (fun x : Word n ↦ hammingNorm x = w)).card = n.choose w := by
  let supp (x : Word n) := univ.filter fun j ↦ x j ≠ 0
  rw [show n.choose w = ((univ : Finset (Fin n)).powersetCard w).card by simp]
  apply card_bij (fun x _ ↦ supp x)
  · exact fun x hx ↦ mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hx).2⟩
  · intro x _ y _ h
    funext j
    have hj := Finset.ext_iff.mp h j
    simp only [supp, mem_filter, mem_univ, true_and] at hj
    have eqbit : ∀ a b : B, (a ≠ 0 ↔ b ≠ 0) → a = b := by decide
    exact eqbit _ _ hj
  · intro s hs
    let x (j : Fin n) : B := if j ∈ s then 1 else 0
    have hx : supp x = s := by ext; simp [supp, x]
    have hw : hammingNorm x = w := (congrArg card hx).trans (mem_powersetCard.mp hs).2
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, hw⟩, hx⟩

/-- **Expected kernel weight spectrum.** For a binary $m\times n$ check matrix sampled with
i.i.d. entries of parameter $0\le p\le1$, the expected number of kernel words of natural weight
$w$ is $\binom nw((1+(1-2p)^w)/2)^m$. The zero word counts at $w=0$, and $w>n$ gives zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.7, Exercise 11.15(2), pp. 230–231, asks for this expectation
for weights through $n$ in the sparse setting. Here it is proved for arbitrary $m,n$, all
$p\in[0,1]$, and every natural weight, with zero count above $n$.
-/
theorem expected_weight_count (m n w : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (∑ H : Matrix (Fin m) (Fin n) (ZMod 2), (matrixLaw m n p hp H).toReal *
      ((univ.filter (fun x : Fin n → ZMod 2 ↦ hammingNorm x = w ∧ H *ᵥ x = 0)).card : ℝ)) =
      n.choose w * ((1 + (1 - 2 * p) ^ w) / 2) ^ m := by
  let E := univ.filter (fun x : Word n ↦ hammingNorm x = w)
  have hrow (H : Matrix (Fin m) (Fin n) B) :
      ((univ.filter (fun x : Word n ↦ hammingNorm x = w ∧ H *ᵥ x = 0)).card : ℝ) =
      ∑ x ∈ E, if H *ᵥ x = 0 then (1 : ℝ) else 0 := by
    simp only [sum_boole, E, filter_filter]
  simp_rw [hrow, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  have hx (x : Word n) (hx : x ∈ E) :
      (∑ H : Matrix (Fin m) (Fin n) B,
        if H *ᵥ x = 0 then (matrixLaw m n p hp H).toReal else 0) =
        ((1 + (1 - 2 * p) ^ w) / 2) ^ m := by
    rw [← sum_filter, probability_mulVec_zero, (mem_filter.mp hx).2]
  rw [sum_congr rfl hx, sum_const, nsmul_eq_mul, show E.card = n.choose w from count_weight ..]

/-- **First-moment distance criterion.** Let $m,n,r$ be natural numbers and $0\le p\le1$.
If the sum of the expected kernel counts at weights $1$ through $r$ is less than one, some
binary $m\times n$ matrix of positive probability under the independent Bernoulli law has no
nonzero kernel word of weight at most $r$. No deterministic row-weight bound is implied.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.7, Exercise 11.15(2), pp. 230–231, asks for the mean weight
counts. Here a finite sum below one gives a positive-probability matrix with no word in the
specified weight range; this is not the sparse asymptotic construction. -/
theorem exists_no_low_weight (m n r : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hs : (∑ w ∈ Icc 1 r, (n.choose w : ℝ) * ((1 + (1 - 2 * p) ^ w) / 2) ^ m) < 1) :
    ∃ H : Matrix (Fin m) (Fin n) (ZMod 2), matrixLaw m n p hp H ≠ 0 ∧
      ∀ x : Fin n → ZMod 2, x ≠ 0 → H *ᵥ x = 0 → r < hammingNorm x := by
  let μ := matrixLaw m n p hp
  let N (H : Matrix (Fin m) (Fin n) B) (w : ℕ) :=
    (univ.filter (fun x : Word n ↦ hammingNorm x = w ∧ H *ᵥ x = 0)).card
  by_contra! hall
  have hrow (H : Matrix (Fin m) (Fin n) B) :
      (μ H).toReal ≤ (μ H).toReal * ∑ w ∈ Icc 1 r, (N H w : ℝ) := by
    by_cases hz : μ H = 0
    · simp [hz]
    obtain ⟨x, hx, hHx, hw⟩ := hall H hz
    have hpos : 0 < N H (hammingNorm x) := card_pos.mpr ⟨x, by simp [hHx]⟩
    have hmem : hammingNorm x ∈ Icc 1 r := mem_Icc.mpr ⟨hammingNorm_pos_iff.mpr hx, hw⟩
    have hsum := single_le_sum (f := fun w ↦ (N H w : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) hmem
    have hone : (1 : ℝ) ≤ N H (hammingNorm x) := by exact_mod_cast hpos
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hone.trans hsum) (μ H).toReal_nonneg
  have h := sum_le_sum (s := univ) fun H _ ↦ hrow H
  have hmass : ∑ H, (μ H).toReal = 1 := by simp only [μ, law_real, mass_sum]
  rw [hmass] at h
  simp_rw [mul_sum] at h
  rw [sum_comm] at h
  exact hs.not_ge (h.trans_eq (sum_congr rfl fun w _ ↦ expected_weight_count m n w hp))

end MathlibExt.Combinatorics.Coding.BernoulliCheckSpectrum
