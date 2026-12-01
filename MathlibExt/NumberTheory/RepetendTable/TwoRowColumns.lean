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
  have hb'cast : (b' : ZMod n) = (b : ZMod n) ^ 2 := by
    rw [← hb'pow, ZMod.natCast_mod, Nat.cast_pow]
  have hb'O : orderOf (b' : ZMod n) = 3 := by
    have hc : Nat.Coprime (orderOf (b : ZMod n)) 2 := by rw [hbO]; decide
    rw [hb'cast, hc.orderOf_pow, hbO]
  have hb'C : Nat.Coprime b' n := by
    apply (ZMod.isUnit_iff_coprime b' n).mp
    rw [hb'cast]
    exact ((ZMod.isUnit_iff_coprime b n).mpr hbC).pow 2
  have hb'n : b' < n := Nat.mod_lt _ (by omega)
  have hb' : b' ∈ B :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by have := habove b' hb'O; omega, hb'n⟩, hb'C, hb'O⟩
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
