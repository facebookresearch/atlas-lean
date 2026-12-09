/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.RepetendTable.DigitDifference
import MathlibExt.NumberTheory.RepetendTable.LastDigit

/-!
# Matching columns of a two-row repetend table

For a modulus `n` and a length `L`, the rows of a repetend table are the bases `c` with
`1 ≤ c < n`, `gcd(c, n) = 1` and multiplicative order `L` modulo `n`, and column `k` is the
multiset of the digits `r_k(c) = ⌊c^(k+1)/n⌋ mod c` over the rows. When the table has exactly two
rows `b ≠ b'`, matching columns `i` and `j` have row differences `D_k = r_k(b') - r_k(b)` with
`D_i = ±D_j`, and they have the same sum (`MetaMathlibExt.repetend_digit_diff_of_columns_eq`;
its docstring gives the source). In particular, when there are exactly two rows and the period is
three, the three columns are pairwise distinct.

## Proof outline

The rows are `b` and `b'`, so column `k` is the two-element multiset `{r_k(b), r_k(b')}`. If
columns `i` and `j` are equal, they have the same sum, and the digit `r_i(b)` lies in column `j`,
so it is `r_j(b)` or `r_j(b')`. In the first case the sums give `r_i(b') = r_j(b')`, hence
`D_i = D_j`; in the second they give `r_i(b') = r_j(b)`, hence `D_i = -D_j`.

For period three, the two rows are represented by `b` and `b^2 mod n`. The digit difference is
zero in the first and last columns but nonzero in the middle column, which separates it from
both. The last column has no zero digits, so it differs from the first column.

## References

* R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*,
  INTEGERS 25 (2025), Article A26: Theorem 2 (pp. 7–8), Lemma 7 (p. 16),
  Lemmas 25 and 28 (p. 36), and Lemma 30 (p. 37).
  https://math.colgate.edu/~integers/z26/z26.pdf
-/

public section

namespace MetaMathlibExt

/-- **Matching columns of a two-row repetend table.** Let $n$ and $L$ be natural numbers and let
$B$ be the set of integers $c$ with $1 \le c < n$, $\gcd(c, n) = 1$ and multiplicative order $L$
modulo $n$. For $c \in B$ and $k \ge 0$ let $r_k(c) = \lfloor c^{k+1}/n \rfloor \bmod c$, and let
$C_k$ be the multiset of the $r_k(c)$ over $c \in B$. Suppose $B$ has exactly two elements, $b$
and $b' \ne b$, and put $D_k = r_k(b') - r_k(b)$. Then for all $i, j \ge 0$ with $C_i = C_j$,
$D_i = D_j$ or $D_i = -D_j$, and the sum of the elements of $C_i$ equals that of $C_j$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 28 (`integers-2025-A26-lem-28`). -/
theorem repetend_digit_diff_of_columns_eq (n L b b' i j : ℕ) :
    let B := (Finset.Ico 1 n).filter fun c => Nat.Coprime c n ∧ orderOf (c : ZMod n) = L
    let C : ℕ → Multiset ℕ := fun k => B.val.map fun c => c ^ (k + 1) / n % c
    let D : ℕ → ℤ := fun k => ((b' ^ (k + 1) / n % b' : ℕ) : ℤ) - (b ^ (k + 1) / n % b : ℕ)
    B.card = 2 → b ∈ B → b' ∈ B → b ≠ b' → C i = C j →
      (D i = D j ∨ D i = -D j) ∧ (C i).sum = (C j).sum := by
  intro B C D hcard hb hb' hne hC
  -- The two rows are `b` and `b'`.
  have hB : B = {b, b'} :=
    (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hb'))
      (by rw [hcard, Finset.card_pair hne])).symm
  -- So column `k` is the pair of the digits of the two rows.
  have hCk (k : ℕ) : C k = {b ^ (k + 1) / n % b, b' ^ (k + 1) / n % b'} := by
    simp [C, hB, Finset.insert_val_of_notMem (Finset.notMem_singleton.mpr hne)]
  refine ⟨?_, congrArg Multiset.sum hC⟩
  -- The digit of `b` in column `i` lies in column `j`, and the two columns have the same sum.
  have hmem : b ^ (i + 1) / n % b ∈ C j := hC ▸ by simp [hCk]
  have hsum := congrArg Multiset.sum hC
  simp only [hCk, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
    Multiset.sum_cons, Multiset.sum_singleton] at hmem hsum
  simp only [D]
  omega

/-- Let $1 < n$, let $b$ be coprime to $n$ with multiplicative order $L$ modulo $n$, and let $k$ be
coprime to $L$. Then $b^k \bmod n$ is a row of the repetend table of length $L$: it lies in
$[1, n)$, is coprime to $n$ and has multiplicative order $L$ modulo $n$. Moreover it is congruent
to $b^k$ modulo $n$. -/
private lemma pow_mod_mem_rows {n L b : ℕ} (k : ℕ) (hn : 1 < n) (hbC : Nat.Coprime b n)
    (hbO : orderOf (b : ZMod n) = L) (hk : Nat.Coprime L k) :
    b ^ k % n ∈ (Finset.Ico 1 n).filter (fun c => Nat.Coprime c n ∧ orderOf (c : ZMod n) = L) ∧
      ((b ^ k % n : ℕ) : ZMod n) = (b : ZMod n) ^ k := by
  have hcast : ((b ^ k % n : ℕ) : ZMod n) = (b : ZMod n) ^ k := by
    rw [ZMod.natCast_mod, Nat.cast_pow]
  have hC : Nat.Coprime (b ^ k % n) n :=
    (ZMod.coprime_mod_iff_coprime (b ^ k) n).2 (hbC.pow_left k)
  have hpos : 1 ≤ b ^ k % n := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.coprime_zero_left] at hC
    omega
  have hO : orderOf ((b ^ k % n : ℕ) : ZMod n) = L := by
    rw [hcast, Nat.Coprime.orderOf_pow (hbO ▸ hk), hbO]
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpos, Nat.mod_lt _ (by omega)⟩, hC, hO⟩, hcast⟩

/-- **Two-row repetend tables of length $3$ have no matched columns.** For a natural number $n$,
let the rows be the integers $b$ with $1 \le b < n$, $\gcd(b, n) = 1$ and multiplicative order $3$
modulo $n$, and let column $j$ be the multiset of the digits $\lfloor b^{j+1}/n \rfloor \bmod b$
over these rows. If there are exactly two rows, then for all distinct $i, j < 3$ columns $i$ and
$j$ are different.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 30 (`integers-2025-A26-lem-30`). -/
theorem repetend_columns_ne_of_card_two_of_three (n : ℕ) :
    let B := (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = 3
    B.card = 2 → ∀ i < 3, ∀ j < 3, i ≠ j →
      (B.val.map fun b => b ^ (i + 1) / n % b) ≠ B.val.map fun b => b ^ (j + 1) / n % b := by
  intro B hcard
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [hcard]; decide : 0 < B.card)
  obtain ⟨hbI, hbC, hbO⟩ := Finset.mem_filter.mp hb
  have hbn := (Finset.mem_Ico.mp hbI).2
  have hn : 1 < n := lt_of_le_of_lt (Finset.mem_Ico.mp hbI).1 hbn
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn⟩
  have habove (c : ℕ) (hc : orderOf (c : ZMod n) = 3) : 2 ≤ c := by
    by_contra! h
    have : c = 0 ∨ c = 1 := by omega
    rcases this with h | h <;> simp [h] at hc
  -- Squaring preserves order three and gives a different row.
  let b' := b ^ 2 % n
  have hb'pow : b ^ 2 % n = b' := rfl
  obtain ⟨hb', hb'cast⟩ : b' ∈ B ∧ (b' : ZMod n) = (b : ZMod n) ^ 2 :=
    pow_mod_mem_rows 2 hn hbC hbO (by decide)
  have hcube : (b : ZMod n) ^ 3 = 1 := hbO ▸ pow_orderOf_eq_one (b : ZMod n)
  have hne : b ≠ b' := by
    intro he
    have hsq : (b : ZMod n) ^ 2 = b :=
      hb'cast.symm.trans (congrArg (fun c : ℕ => (c : ZMod n)) he.symm)
    have hone : (b : ZMod n) = 1 := by
      calc
        (b : ZMod n) = (b : ZMod n) ^ 2 := hsq.symm
        _ = (b : ZMod n) * b := pow_two _
        _ = (b : ZMod n) ^ 2 * b := congrArg (· * (b : ZMod n)) hsq.symm
        _ = (b : ZMod n) ^ 3 := (pow_succ _ 2).symm
        _ = 1 := hcube
    simp [hone] at hbO
  let r (c j : ℕ) := c ^ (j + 1) / n % c
  let C (j : ℕ) := B.val.map (fun c => r c j)
  let D (j : ℕ) : ℤ := (r b' j : ℤ) - r b j
  have hfirst (c : ℕ) (hc : c ∈ B) : r c 0 = 0 := by
    have hcn := (Finset.mem_Ico.mp (Finset.mem_filter.mp hc).1).2
    simp [r, Nat.div_eq_of_lt hcn]
  have hD0 : D 0 = 0 := by simp [D, hfirst b hb, hfirst b' hb']
  -- The residues of the third, fourth and sixth powers simplify the difference formula.
  have hval (m : ℕ) : b ^ m % n = ((b : ZMod n) ^ m).val := by
    rw [← Nat.cast_pow, ZMod.val_natCast]
  have hpow3 : b ^ 3 % n = 1 := by rw [hval, hcube, ZMod.val_one]
  have hpow4 : b ^ 4 % n = b := by
    rw [hval, pow_succ, hcube, one_mul, ZMod.val_cast_of_lt hbn]
  have hpow6 : b ^ 6 % n = 1 := by
    rw [hval, show 6 = 3 * 2 by decide, pow_mul, hcube, one_pow, ZMod.val_one]
  have hdiff (j : ℕ) : (n : ℤ) * D j =
      (b' : ℤ) * (b ^ (2 * j) % n : ℕ) - (b ^ (2 * (j + 1)) % n : ℕ) -
        (b : ℤ) * (b ^ j % n : ℕ) + (b ^ (j + 1) % n : ℕ) := by
    simpa only [D, r, b', Nat.one_mul, pow_one, Nat.mod_eq_of_lt hbn] using
      repetend_digit_sub_eq n b 1 2 j j (by omega) hbC
  have hnZ : (n : ℤ) ≠ 0 := by omega
  have hD2 : D 2 = 0 := by
    have h := hdiff 2
    norm_num only [Nat.reduceMul, Nat.reduceAdd] at h
    rw [hpow4, hpow6, hpow3, hb'pow] at h
    have hz : (n : ℤ) * D 2 = 0 := by linear_combination h
    exact (mul_eq_zero.mp hz).resolve_left hnZ
  have hD1 : D 1 ≠ 0 := by
    intro hz
    have h := hdiff 1
    norm_num only [Nat.reduceMul, Nat.reduceAdd] at h
    rw [hpow4, hb'pow, pow_one, Nat.mod_eq_of_lt hbn, hz, mul_zero] at h
    have hf : ((b' : ℤ) - b) * ((b : ℤ) + b' + 1) = 0 := by linear_combination -h
    exact (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne.symm)) (by omega)) hf
  -- Zero occurs in the first column and cannot occur in the last column.
  have h02 : C 0 ≠ C 2 := by
    intro hm
    have hz : 0 ∈ C 0 := Multiset.mem_map.mpr ⟨b, hb, hfirst b hb⟩
    rw [hm] at hz
    obtain ⟨c, hc, hc0⟩ := Multiset.mem_map.mp hz
    obtain ⟨_, hcC, hcO⟩ := Finset.mem_filter.mp (show c ∈ B from hc)
    have hlast := repetend_last_digit_ne_zero n c hn (habove c hcO) hcC
    exact (by simpa only [hcO] using hlast : r c 2 ≠ 0) hc0
  have hmatch (i j : ℕ) (h : C i = C j) : D i = D j ∨ D i = -D j :=
    (repetend_digit_diff_of_columns_eq n 3 b b' i j hcard hb hb' hne h).1
  have hsorted (i j : ℕ) (hj : j < 3) (hij : i < j) : C i ≠ C j := by
    have hpairs : i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 2 := by omega
    rcases hpairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · intro h
      rcases hmatch 0 1 h with h | h <;> omega
    · exact h02
    · intro h
      rcases hmatch 1 2 h with h | h <;> omega
  intro i hi j hj hij
  exact (lt_or_gt_of_ne hij).elim (hsorted i j hj) (fun h => (hsorted j i hi h).symm)

end MetaMathlibExt

/-!
## Two rows of order four

For a natural modulus $n$ with exactly two small coprime bases of order four, the two rows are
inverses. Their middle columns have nonzero signed digit differences; equal differences and equal
sums would force the product of the two bases to be one. The first and last columns have zero
row difference but different sums. This proves Lemma 32 without classifying the modulus.

## References

* R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
  Article A26, https://math.colgate.edu/~integers/z26/z26.pdf. Lemma 7 (p. 16),
  Lemma 28 (p. 36), and Lemma 32 (pp. 37–38).
-/

namespace MetaMathlibExt

/-- **Two-row repetend tables of length $4$ have no matched columns.** For a natural number $n$,
let the rows be the integers $b$ with $1 \le b < n$, $\gcd(b, n) = 1$ and multiplicative order $4$
modulo $n$, and let column $j$ be the multiset of the digits $\lfloor b^{j+1}/n \rfloor \bmod b$
over these rows. If there are exactly two rows, then for all distinct $i, j < 4$ columns $i$ and
$j$ are different.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 32 (`integers-2025-A26-lem-32`). -/
public theorem repetend_columns_ne_of_card_two_of_four (n : ℕ) :
    let B := (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = 4
    B.card = 2 → ∀ i < 4, ∀ j < 4, i ≠ j →
      (B.val.map fun b => b ^ (i + 1) / n % b) ≠ B.val.map fun b => b ^ (j + 1) / n % b := by
  intro B hcard
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  obtain ⟨hbI, hbCop, hbOrd⟩ := Finset.mem_filter.mp hb
  obtain ⟨hb₁, hbN⟩ := Finset.mem_Ico.mp hbI
  have hn : 1 < n := by omega
  let c := b ^ 3 % n
  obtain ⟨hc, hcCast⟩ : c ∈ B ∧ (c : ZMod n) = (b : ZMod n) ^ 3 :=
    pow_mod_mem_rows 3 hn hbCop hbOrd (by decide)
  obtain ⟨hcI, hcCop, -⟩ := Finset.mem_filter.mp hc
  obtain ⟨hc₁, hcN⟩ := Finset.mem_Ico.mp hcI
  have hb₂ : 2 ≤ b := by
    by_contra! h
    rw [show b = 1 by omega, Nat.cast_one, orderOf_one] at hbOrd
    omega
  have hne : b ≠ c := by
    intro h
    have heq : (b : ZMod n) ^ 3 = b := h ▸ hcCast.symm
    have hpow : (b : ZMod n) ^ 2 = 1 := calc
      _ = (b : ZMod n) ^ 3 * b := by rw [heq, pow_two]
      _ = (b : ZMod n) ^ 4 := (pow_succ _ 3).symm
      _ = 1 := by rw [← hbOrd, pow_orderOf_eq_one]
    have hdvd := orderOf_dvd_of_pow_eq_one hpow
    rw [hbOrd] at hdvd
    omega
  have hB : B = {b, c} :=
    (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc))
      (by rw [hcard, Finset.card_pair hne])).symm
  -- Both rows use the same four remainders, in opposite cyclic orders.
  let r := b ^ 2 % n
  have hbPow (k : ℕ) : b ^ k % n = b ^ (k % 4) % n := by
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, Nat.cast_pow, ← hbOrd, pow_mod_orderOf]
  have hcPow (k : ℕ) : c ^ k % n = b ^ (3 * k % 4) % n := by
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, Nat.cast_pow, hcCast, ← pow_mul, ← hbOrd,
      pow_mod_orderOf]
  let d (a k : ℕ) : ℤ := (a ^ (k + 1) / n % a : ℕ)
  have step (a k : ℕ) (ha : a < n) (hcop : Nat.Coprime a n) :
      (n : ℤ) * d a k = (a : ℤ) * (a ^ k % n : ℕ) - (a ^ (k + 1) % n : ℕ) := by
    have h := repetend_digit_sub_eq n a 1 1 0 k (by omega) hcop
    dsimp only at h
    simpa only [d, Nat.mul_one, Nat.one_mul, Nat.mul_zero, pow_zero, pow_one, zero_add,
      Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha, Nat.zero_mod, Nat.cast_zero,
      Nat.cast_one, sub_zero, mul_one, sub_add_cancel] using h
  have hb1 : (n : ℤ) * d b 1 = (b : ℤ) ^ 2 - r := by
    simpa only [pow_one, Nat.mod_eq_of_lt hbN, ← pow_two] using step b 1 hbN hbCop
  have hc1 : (n : ℤ) * d c 1 = (c : ℤ) ^ 2 - r := by
    have h := step c 1 hcN hcCop
    rw [show 1 + 1 = 2 by rfl, hcPow 2] at h
    simpa only [pow_one, Nat.mod_eq_of_lt hcN, ← pow_two] using h
  have hb2 : (n : ℤ) * d b 2 = (b : ℤ) * r - c := step b 2 hbN hbCop
  have hc2 : (n : ℤ) * d c 2 = (c : ℤ) * r - b := by
    have h := step c 2 hcN hcCop
    rw [show 2 + 1 = 3 by rfl, hcPow 2, hcPow 3,
      show 3 * 2 % 4 = 2 by decide, show 3 * 3 % 4 = 1 by decide] at h
    simpa only [pow_one, Nat.mod_eq_of_lt hbN] using h
  have hb3 : (n : ℤ) * d b 3 = (b : ℤ) * c - 1 := by
    have h := step b 3 hbN hbCop
    rw [show 3 + 1 = 4 by rfl, hbPow 4, show 4 % 4 = 0 by decide] at h
    simpa only [pow_zero, Nat.mod_eq_of_lt hn, Nat.cast_one] using h
  have hc3 : (n : ℤ) * d c 3 = (c : ℤ) * b - 1 := by
    have h := step c 3 hcN hcCop
    rw [show 3 + 1 = 4 by rfl, hcPow 3, hcPow 4,
      show 3 * 3 % 4 = 1 by decide, show 3 * 4 % 4 = 0 by decide] at h
    simpa only [pow_zero, pow_one, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hbN, Nat.cast_one] using h
  let D (k : ℕ) := d c k - d b k
  let S (k : ℕ) := d b k + d c k
  have hD1 : (n : ℤ) * D 1 = ((c : ℤ) - b) * (b + c) := by
    dsimp only [D]
    linear_combination hc1 - hb1
  have hD2 : (n : ℤ) * D 2 = ((c : ℤ) - b) * (r + 1) := by
    dsimp only [D]
    linear_combination hc2 - hb2
  have digit_zero (a : ℕ) (ha : a < n) : d a 0 = 0 := by
    simp only [d, zero_add, pow_one, Nat.div_eq_of_lt ha, Nat.zero_mod, Nat.cast_zero]
  have hD0 : D 0 = 0 := by simp [D, digit_zero b hbN, digit_zero c hcN]
  have hD3 : D 3 = 0 := by
    have h : (n : ℤ) * D 3 = 0 := by
      dsimp only [D]
      linear_combination hc3 - hb3
    exact (mul_eq_zero.mp h).resolve_left (by omega)
  have hcb : (c : ℤ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
  have hD1' : D 1 ≠ 0 := fun h =>
    (mul_ne_zero hcb (show (b : ℤ) + c ≠ 0 by omega))
      (by simpa only [h, mul_zero] using hD1.symm)
  have hD2' : D 2 ≠ 0 := fun h =>
    (mul_ne_zero hcb (show (r : ℤ) + 1 ≠ 0 by omega))
      (by simpa only [h, mul_zero] using hD2.symm)
  have hbc : (2 : ℤ) ≤ (b : ℤ) * c := calc
    _ ≤ (b : ℤ) := by omega
    _ = (b : ℤ) * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hS0 : S 0 = 0 := by simp [S, digit_zero b hbN, digit_zero c hcN]
  have hS3 : S 3 ≠ 0 := by
    intro h
    have hb0 : d b 3 = 0 := by
      have hb' : 0 ≤ d b 3 := Int.natCast_nonneg _
      have hc' : 0 ≤ d c 3 := Int.natCast_nonneg _
      dsimp only [S] at h
      omega
    rw [hb0, mul_zero] at hb3
    omega
  have middle (hd : D 1 = D 2 ∨ D 1 = -D 2) (hs : S 1 = S 2) : False := by
    have hsum : (b : ℤ) + c = r + 1 := by
      rcases hd with h | h
      · have hf : ((c : ℤ) - b) * (b + c - (r + 1)) = 0 := by
          linear_combination -hD1 + hD2 + (n : ℤ) * h
        exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left hcb)
      · have hf : ((c : ℤ) - b) * (b + c + r + 1) = 0 := by
          linear_combination -hD1 - hD2 + (n : ℤ) * h
        have := (mul_eq_zero.mp hf).resolve_left hcb
        omega
    dsimp only [S] at hs
    have hprod : 2 * ((b : ℤ) * c - 1) = 0 := by
      linear_combination hb1 + hc1 - hb2 - hc2 - (n : ℤ) * hs + ((b : ℤ) + c + 2) * hsum
    omega
  let C (k : ℕ) := B.val.map fun a => a ^ (k + 1) / n % a
  suffices sorted : ∀ i j : ℕ, i < j → j < 4 → C i ≠ C j by
    intro i hi j hj hij h
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact sorted i j hlt hj h
    · exact sorted j i hgt hi h.symm
  intro i j hij hj h
  obtain ⟨hd, hs⟩ := repetend_digit_diff_of_columns_eq n 4 b c i j hcard hb hc hne h
  have hzero : D i = 0 ↔ D j = 0 := by
    change D i = D j ∨ D i = -D j at hd
    rcases hd with hd | hd <;> simp [hd]
  have hsum : S i = S j := by
    change (C i).sum = (C j).sum at hs
    simp only [C, hB, Finset.insert_val_of_notMem (Finset.notMem_singleton.mpr hne),
      Finset.singleton_val, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton] at hs
    dsimp only [S, d]
    exact_mod_cast hs
  have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
      (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hD1' (hzero.mp hD0)
  · exact hD2' (hzero.mp hD0)
  · exact hS3 (hsum.symm.trans hS0)
  · exact middle hd hsum
  · exact hD1' (hzero.mpr hD3)
  · exact hD2' (hzero.mpr hD3)

end MetaMathlibExt
