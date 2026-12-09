/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Fib.Basic
public import MathlibExt.Combinatorics.Enumerative.UpperWythoffUnsumPalindrome
import all MathlibExt.Combinatorics.Enumerative.UpperWythoffUnsumPalindrome

/-!
# Digit sums of the words between upper Wythoff unsum markers

## References

* Wieb Bosma, René Bruin, Robbert Fokkink, Jonathan Grube, Anniek Reuijl, and Thian Tromp,
  *Using Walnut to Solve Problems from the OEIS*, Journal of Integer Sequences 28 (2025),
  Article 25.3.8, Lemma 2 (p. 4) and Lemma 3 (p. 5).
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Fokkink/fokkink9.html
-/

namespace MetaMathlibExt

open upperWythoffUnsumPalindrome_reverse

private theorem wythoffLettersSum : ∀ n : ℕ, (letters n).sum = Nat.fib (n + 5)
  | 0 => by rfl
  | 1 => by rfl
  | n + 2 => by
      calc
        (letters (n + 2)).sum = Nat.fib ((n + 5) + 1) + Nat.fib (n + 5) := by
          rw [letters_rec, List.sum_append, wythoffLettersSum (n + 1), wythoffLettersSum n]
        _ = Nat.fib ((n + 5) + 2) := by
          have hf : Nat.fib ((n + 5) + 2) = Nat.fib (n + 5) + Nat.fib ((n + 5) + 1) :=
            Nat.fib_add_two
          omega

private theorem wythoffEndingSum (n : ℕ) : (ending n).sum = 8 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [ending, List.sum_reverse] using ih

private theorem wythoffEnclosedCentralSum (n : ℕ) :
    (enclosed (central n)).sum + 2 = Nat.fib (n + 6) := by
  have h := wythoffLettersSum (n + 1)
  rw [letters_ending, List.sum_append, wythoffEndingSum] at h
  change (central n).sum + 8 = Nat.fib (n + 6) at h
  simp only [enclosed, List.sum_append, List.sum_cons, List.sum_nil]
  omega

private theorem wythoffBlockSum (n : ℕ) :
    ∀ (j : ℕ) (hj : j < (blocks n).length),
      ((blocks n)[j]'hj).sum + 2 = Nat.fib (j / 2 + 5) := by
  induction n with
  | zero =>
      intro j hj
      have hlt : j < 3 := by simpa [blocks_length] using hj
      have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases h with rfl | rfl | rfl <;> rfl
  | succ n ih =>
      intro j hj
      simp only [blocks] at hj ⊢
      by_cases hleft : j < (blocks n).length
      · simpa only [List.getElem_append_left hleft] using ih j hleft
      · have hright : (blocks n).length ≤ j := by omega
        have hbound : j < (blocks n).length + 2 := by simpa using hj
        have hlen := blocks_length n
        rw [List.getElem_append_right hright]
        have hpos : j - (blocks n).length = 0 ∨ j - (blocks n).length = 1 := by omega
        rcases hpos with hzero | hone
        · have hindex : j / 2 + 5 = n + 6 := by omega
          simpa [hzero, hindex] using wythoffEnclosedCentralSum n
        · have hindex : j / 2 + 5 = (n + 1) + 6 := by omega
          simpa [hone, hindex] using wythoffEnclosedCentralSum (n + 1)

/-- **Digit sums of the words between markers.** Let $F_n$ be the Fibonacci numbers, with
$F_0 = 0$ and $F_1 = 1$. For every $j$ (words counted from zero), the digit sum of the $j$-th
word between markers of the unsum gap sequence, plus $2$, equals $F_{\lfloor j/2 \rfloor + 5}$.

So the digit sums are $3, 3, 6, 6, 11, \ldots$; adding the preceding marker digit $2$ gives
$F_5, F_5, F_6, F_6, F_7, \ldots$, which is how the source's Lemma 3 must be read, since the
bare digit sum of the first word is $3 \ne F_5 = 5$.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Lemma 3 (`jis-2025-25.3.8-lem-3`). -/
public theorem upperWythoffUnsumWord_sum_add_two (j : ℕ) :
    (upperWythoffUnsumWord j).sum + 2 = Nat.fib (j / 2 + 5) := by
  have hj : j < (blocks j).length := by rw [blocks_length]; omega
  rw [upperWythoffUnsumPalindrome_tendsto.word_eq_block hj]
  exact wythoffBlockSum j j hj

/-- **Digit sums between markers are two less than Fibonacci numbers.** For every $j$, the digit
sum of the $j$-th word between markers of the unsum gap sequence, plus $2$, is a Fibonacci
number: it equals $F_m$ for some natural number $m$.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Lemma 2 (`jis-2025-25.3.8-lem-2`). -/
public theorem upperWythoffUnsumWord_sum_add_two_isFib (j : ℕ) :
    ∃ m, (upperWythoffUnsumWord j).sum + 2 = Nat.fib m :=
  ⟨j / 2 + 5, upperWythoffUnsumWord_sum_add_two j⟩

end MetaMathlibExt
