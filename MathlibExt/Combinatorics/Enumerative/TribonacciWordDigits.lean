/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.TrithoffRowDifference
public import MathlibExt.Combinatorics.InfiniteWord.Tribonacci

/-! # Reading letters of the Tribonacci word from numeration digits -/

namespace MetaMathlibExt

open InfiniteWord

private abbrev W := tribonacciWordApprox

private lemma length_block : ∀ n, (W n).length = tribonacci (n + 3)
  | 0 | 1 | 2 => rfl
  | n + 3 => by
    rw [tribonacciWordApprox_length_add_three, length_block (n + 2), length_block (n + 1),
      length_block n, tribonacci_add_three (n + 3)]
    ac_rfl

-- Read the largest digit first. Its weight is precisely the length of the word for
-- the remaining digits, so a leading one skips a complete block of the infinite word.
private def address : List ℕ → ℕ
  | [] => 0
  | d :: v => d * (W v.length).length + address v

private lemma value_snoc (w : List ℕ) (d : ℕ) :
    tribonacciValue (w ++ [d]) = tribonacciValue w + d * tribonacci (w.length + 3) := by
  unfold tribonacciValue
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl; intro i hi; rw [List.getD_append _ _ _ _ (Finset.mem_range.mp hi)]
  · simp [List.getD_eq_getElem?_getD]

private lemma address_eq_value : ∀ v, address v = tribonacciValue v.reverse
  | [] => rfl
  | d :: v => by rw [address, length_block, address_eq_value v, List.reverse_cons, value_snoc,
      List.length_reverse, Nat.add_comm]

private def letter (w : List ℕ) : TribonacciLetter :=
  if w.getD 0 0 = 0 then .a else if w.getD 1 0 = 0 then .b else .c

private lemma letter_zero_pad (w u : List ℕ) : letter (w ++ 0 :: u) = letter w := by
  rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩ <;> rfl

private abbrev Valid (v : List ℕ) := IsTribonacciRepr v (tribonacciValue v)

private lemma tail_valid {d : ℕ} {v : List ℕ} (h : Valid (d :: v)) : Valid v :=
  ⟨fun i hi ↦ h.1 i (List.mem_cons_of_mem _ hi),
    fun hi ↦ h.2.1 (List.infix_cons_iff.mpr (.inr hi)), rfl⟩

-- Transfer a known letter to the same relative position in a later finite word.
private lemma block_lookup {α : Type*} {pre block whole : List α} {i : ℕ} {x : α}
    (h : pre ++ block <+: whole) (hi : block[i]? = some x) : whole[pre.length + i]? = some x := by
  obtain ⟨suffix, rfl⟩ := h
  obtain ⟨hb, _⟩ := List.getElem?_eq_some_iff.mp hi
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left]; exact hi

private lemma middle_prefix : ∀ k, W (k + 1) ++ W k <+: W (k + 2)
  | 0 => by decide
  | k + 1 => List.prefix_append _ _

-- The legal prefixes 0, 10, 110 select the first, second, third constituent word.
-- Each ends in zero, so removing it does not change the two low digits with zero padding.
private lemma decode : ∀ v, Valid v → (W v.length)[address v]? = some (letter v.reverse)
  | [], _ => rfl
  | a :: v, h => by
    have hv := tail_valid h
    have ha : a ≤ 1 := h.1 a (by simp)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
    · have hd := decode v hv
      have e := block_lookup (pre := [])
        (by simpa using tribonacciWordApprox_prefix_succ v.length) hd
      simpa [address, List.reverse_cons, letter_zero_pad] using e
    · cases v with
      | nil => rfl
      | cons b v =>
        have hb : b ≤ 1 := hv.1 b (by simp)
        have hv' := tail_valid hv
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
        · have hd := decode v hv'
          have e := block_lookup (middle_prefix v.length) hd
          simpa only [address, List.length_cons, List.reverse_cons, List.append_assoc,
            List.singleton_append, Nat.one_mul, Nat.zero_mul, Nat.zero_add, letter_zero_pad] using e
        · cases v with
          | nil => rfl
          | cons c v =>
            have hc : c = 0 := by
              have hb' := hv'.1 c (by simp)
              by_contra! hne; obtain rfl : c = 1 := by omega
              exact h.2.1 ⟨[], v, rfl⟩
            subst c
            have hd := decode v (tail_valid hv')
            have e := block_lookup (pre := W (v.length + 2) ++ W (v.length + 1))
              (whole := W (v.length + 3)) (List.prefix_refl _) hd
            simpa only [address, List.length_cons, List.reverse_cons, List.append_assoc,
              List.singleton_append, Nat.one_mul, Nat.zero_mul, Nat.zero_add, List.length_append,
              Nat.add_assoc, List.cons_append, List.nil_append, letter_zero_pad] using e

/-- **Duchêne–Rigo: letters of the Tribonacci word from Tribonacci representations.** Let $w$
be a Tribonacci representation of a natural number $m$, listed least significant digit first
with missing digits read as $0$; leading zeros in the printed numeral are allowed. In the
usual most-significant-first display, the letter of the
infinite Tribonacci word at position $m$ (counted from $0$) is $a$ if the representation ends
in $0$, $b$ if it ends in $01$, and $c$ if it ends in $11$.

Sources:
- E. Duchêne and M. Rigo, *A morphic approach to combinatorial games: the Tribonacci case*,
  [Remark 2.5, pp. 379–380](https://www.numdam.org/article/ITA_2008__42_2_375_0.pdf#page=5),
  state the ending rule for the canonical numeral of $n-1$ at the one-based position $n$.
- E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to Tribonacci
  Numbers*, [§2.4, Theorem 1, p. 7](https://cs.uwaterloo.ca/journals/JIS/VOL28/Khovanova/khova43.pdf#page=7),
  restate the Duchêne–Rigo rule. Here $m=n-1$ is zero-based and the numeral may be zero-padded. -/
public theorem tribonacciWord_eq_of_isTribonacciRepr (m : ℕ) (w : List ℕ)
    (hw : IsTribonacciRepr w m) :
    InfiniteWord.tribonacciWord m =
      if w.getD 0 0 = 0 then .a else if w.getD 1 0 = 0 then .b else .c := by
  obtain ⟨bits, noTriple, value⟩ := hw
  have valid : Valid w.reverse :=
    ⟨by simpa using bits, fun h ↦ noTriple (by simpa using h.reverse), rfl⟩
  have idx : address w.reverse = m := by
    simpa [address_eq_value] using (show tribonacciValue w = m from value)
  have hd := decode w.reverse valid
  rw [idx, List.reverse_reverse, List.length_reverse] at hd
  obtain ⟨hm, hletter⟩ := List.getElem?_eq_some_iff.mp hd
  change tribonacciWord m = letter w
  rw [← hletter]
  rcases le_total m w.length with h | h
  · exact (tribonacciWord_eq_getElem_of_le _ _ h hm).symm
  · exact ((tribonacciWordApprox_prefix h).getElem hm).symm

end MetaMathlibExt
