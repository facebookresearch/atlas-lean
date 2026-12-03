/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Order.Interval.Finset.Nat

/-!
# Decimal digit insertion

For every positive natural number $n$, the number of distinct values at most $10n$ obtained by
inserting a decimal digit without creating a leading zero equals the decimal digit sum of $n$.

We compare the most significant digits by bounding the value of the remaining digits. If the
inserted digit equals the leading digit, moving the insertion past it leaves the value unchanged.

## References

* Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29 (2026),
  Article 26.1.8, pp. 1–23, §2.4, Theorem 6 (p. 7; proof on pp. 7–8),
  <https://cs.uwaterloo.ca/journals/JIS/VOL29/Fried/fried21.pdf>.
-/

namespace MetaMathlibExt

open Finset

-- Here `k` is a lower bound on a digit inserted in the most significant position only.
private def smallInsertions (l : List ℕ) (k : ℕ) : Finset ℕ :=
  ((((range (l.length + 1)) ×ˢ range 10).filter (fun p => p.1 = l.length → k ≤ p.2)).image
    (fun p => Nat.ofDigits 10 (l.insertIdx p.1 p.2))).filter (· ≤ 10 * Nat.ofDigits 10 l)

private theorem mem_smallInsertions {l : List ℕ} {k y : ℕ} :
    y ∈ smallInsertions l k ↔ y ≤ 10 * Nat.ofDigits 10 l ∧
      ∃ i x : ℕ, i ≤ l.length ∧ x < 10 ∧ (i = l.length → k ≤ x) ∧
        Nat.ofDigits 10 (l.insertIdx i x) = y := by
  simp only [smallInsertions, mem_filter, mem_image, mem_product, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨⟨i, x⟩, ⟨⟨hi, hx⟩, hk⟩, heq⟩, hy⟩
    exact ⟨hy, i, x, hi, hx, hk, heq⟩
  · rintro ⟨hy, i, x, hi, hx, hk, heq⟩
    exact ⟨⟨(i, x), ⟨⟨hi, hx⟩, hk⟩, heq⟩, hy⟩

-- Inserting below the leading digit is the same as inserting in the lower block.
private theorem ofDigits_insertIdx_append_singleton (l : List ℕ) {i : ℕ}
    (hi : i ≤ l.length) (x d : ℕ) :
    Nat.ofDigits 10 ((l ++ [d]).insertIdx i x) =
      Nat.ofDigits 10 (l.insertIdx i x) + 10 ^ (l.length + 1) * d := by
  have h := List.insertIdx_comm x d hi (Nat.le_refl l.length)
  rw [← List.length_insertIdx_of_le_length hi x] at h
  simp only [List.insertIdx_length_self] at h
  rw [← h, Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_insertIdx_of_le_length hi]

-- The smaller leading digits give distinct values, disjoint from the unchanged-leading block.
private theorem card_smallInsertions_append (l : List ℕ) (d k : ℕ)
    (hl : ∀ x ∈ l, x < 10) (hd : d < 10) :
    (smallInsertions (l ++ [d]) k).card = d - k + (smallInsertions l 0).card := by
  let p := 10 ^ (l.length + 1)
  let a := Nat.ofDigits 10 (l ++ [d])
  let b := 10 * Nat.ofDigits 10 l
  have hlen : (l ++ [d]).length = l.length + 1 := by simp
  have ha : a < p := by
    change Nat.ofDigits 10 (l ++ [d]) < 10 ^ (l.length + 1)
    rw [← hlen]
    apply Nat.ofDigits_lt_base_pow_length (by decide)
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hl x hx
    · rw [List.mem_singleton.mp hx]
      exact hd
  have hb : b < p := by
    change 10 * Nat.ofDigits 10 l < 10 ^ (l.length + 1)
    rw [pow_succ, Nat.mul_comm (10 ^ l.length) 10]
    exact Nat.mul_lt_mul_of_pos_left (Nat.ofDigits_lt_base_pow_length (by decide) hl) (by decide)
  have hthreshold : 10 * Nat.ofDigits 10 (l ++ [d]) = b + p * d := by
    simp only [p, b, Nat.ofDigits_append, Nat.ofDigits_singleton, pow_succ, Nat.mul_add]
    ac_rfl
  have hleading (x : ℕ) :
      Nat.ofDigits 10 ((l ++ [d]).insertIdx (l ++ [d]).length x) = a + p * x := by
    rw [List.insertIdx_length_self, Nat.ofDigits_append, Nat.ofDigits_singleton, hlen]
  have hlower {i : ℕ} (hi : i ≤ l.length) (x : ℕ) :
      Nat.ofDigits 10 ((l ++ [d]).insertIdx i x) = Nat.ofDigits 10 (l.insertIdx i x) + p * d :=
    ofDigits_insertIdx_append_singleton l hi x d
  -- The lower block cannot reverse a strict comparison of the leading digits.
  have hblock {x y u v : ℕ} (hxy : x < y) (hu : u < p) : u + p * x < v + p * y := by
    have hmul := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hxy)
    rw [Nat.mul_succ] at hmul
    omega
  let first := (Ico k d).image fun x => a + p * x
  let later := (smallInsertions l 0).image fun z => z + p * d
  have hsplit : smallInsertions (l ++ [d]) k = first ∪ later := by
    ext y
    simp only [first, later, mem_smallInsertions (l := l ++ [d]), hthreshold, mem_union,
      mem_image, mem_Ico]
    constructor
    · rintro ⟨hy, i, x, hi, hx, hk, hval⟩
      by_cases hi' : i ≤ l.length
      · right
        rw [hlower hi'] at hval
        refine ⟨_, mem_smallInsertions.mpr ⟨?_, i, x, hi', hx, fun _ => Nat.zero_le x, rfl⟩,
          hval⟩
        change Nat.ofDigits 10 (l.insertIdx i x) ≤ b
        omega
      · have htop : i = (l ++ [d]).length := by omega
        subst i
        rw [hleading] at hval
        rcases lt_trichotomy x d with hlt | heq | hgt
        · exact Or.inl ⟨x, ⟨hk rfl, hlt⟩, hval⟩
        · subst x
          -- Inserting another `d` before or after `d` produces the same list.
          right
          refine ⟨a, mem_smallInsertions.mpr ⟨?_, l.length, d, le_rfl, hd,
            fun _ => Nat.zero_le d, by rw [List.insertIdx_length_self]⟩, hval⟩
          change a ≤ b
          omega
        · have h := hblock (v := a) hgt hb
          omega
    · rintro (⟨x, ⟨hk, hxd⟩, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨(hblock hxd ha).le, (l ++ [d]).length, x, le_rfl, hxd.trans hd,
          fun _ => hk, hleading x⟩
      · obtain ⟨hz, i, x, hi, hx, _, hval⟩ := mem_smallInsertions.mp hz
        exact ⟨Nat.add_le_add_right hz _, i, x, by omega, hx, fun heq => by omega,
          (hlower hi x).trans (congrArg (· + p * d) hval)⟩
  have hdisjoint : Disjoint first later := by
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨z, _, heq⟩ := mem_image.mp hz
    exact (hblock (v := z) (mem_Ico.mp hx).2 ha).ne heq.symm
  rw [hsplit, card_union_of_disjoint hdisjoint]
  dsimp only [first, later]
  rw [card_image_of_injective, card_image_of_injective, Nat.card_Ico]
  · exact fun _ _ h => Nat.add_right_cancel h
  · intro x y h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 10)) (Nat.add_left_cancel h)

private theorem card_smallInsertions_zero (l : List ℕ) (hl : ∀ x ∈ l, x < 10) :
    (smallInsertions l 0).card = l.sum + 1 := by
  induction l using List.reverseRecOn with
  | nil => decide
  | append_singleton l d ih =>
    have ht : ∀ x ∈ l, x < 10 := fun x hx => hl x (List.mem_append_left _ hx)
    rw [card_smallInsertions_append l d 0 ht (hl d (by simp)), ih ht]
    simp only [Nat.sub_zero, List.sum_append, List.sum_singleton]
    omega

/-- **Inserting a digit and the digit sum.** Let $n \ge 1$ have the $\ell$ decimal digits
$d_{\ell-1} \dots d_1 d_0$, so that $n = \sum_{j<\ell} d_j 10^j$. Let $S(n)$ be the set of the
numbers $\sum_{j<i} d_j 10^j + x \cdot 10^i + \sum_{i \le j < \ell} d_j 10^{j+1}$ with
$0 \le i \le \ell$ and $x \in \{0, \dots, 9\}$, excluding $i = \ell$ with $x = 0$: these are the
numbers obtained by inserting one decimal digit $x$ anywhere in the decimal expansion of $n$,
without creating a leading zero. Then the number of elements of $S(n)$ that are at most $10n$,
that is, the position of $10n$ when $S(n)$ is listed in increasing order, equals the digit sum
$d_0 + d_1 + \dots + d_{\ell-1}$ of $n$ (A007953).

Source: Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29
(2026), Article 26.1.8, Theorem 6 (`jis-2026-26.1.8-thm-6`). -/
public theorem card_digitInsertion_le_ten_mul_eq_digitSum (n : ℕ) (hn : 1 ≤ n) :
    let L := Nat.digits 10 n
    let S : Finset ℕ := (((Finset.range (L.length + 1)) ×ˢ Finset.range 10).filter
        fun p => ¬(p.1 = L.length ∧ p.2 = 0)).image fun p => Nat.ofDigits 10 (L.insertIdx p.1 p.2)
    (S.filter (· ≤ 10 * n)).card = L.sum := by
  have hne : n ≠ 0 := by omega
  have hdigits : ∀ x ∈ Nat.digits 10 n, x < 10 := fun _ => Nat.digits_lt_base (by decide)
  have hlast := Nat.getLast_digit_ne_zero 10 hne
  have hcard : (smallInsertions (Nat.digits 10 n) 1).card = (Nat.digits 10 n).sum := by
    rcases List.eq_nil_or_concat (Nat.digits 10 n) with he | ⟨l, d, he⟩
    · exact (Nat.digits_ne_nil_iff_ne_zero.mpr hne he).elim
    rw [List.concat_eq_append] at he
    have hd0 : d ≠ 0 := by simpa [he] using hlast
    rw [he] at hdigits ⊢
    have hl : ∀ x ∈ l, x < 10 := fun x hx => hdigits x (List.mem_append_left _ hx)
    rw [card_smallInsertions_append l d 1 hl (hdigits d (by simp)), card_smallInsertions_zero l hl]
    simp only [List.sum_append, List.sum_singleton]
    omega
  simpa only [smallInsertions, Nat.ofDigits_digits, Nat.one_le_iff_ne_zero, not_and] using hcard

end MetaMathlibExt
