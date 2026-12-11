/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ListRecovery
import Mathlib.Tactic

/-!
# From zero-error list recovery to group tests

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.7, Exercise 22.10, p. 431, asks for a list-disjunct test matrix
from an identity inner code. Here an inclusive candidate limit $L$ gives separation for
disjoint sets with combined size strictly greater than $L$, not the printed equality boundary.
-/

@[expose] public section

namespace Cslib.CodingTheory.ListRecoveryTests

open Finset

variable {I A : Type*} [DecidableEq A]

/-- **Symbol test on a codeword.** For words on a coordinate set $I$ with alphabet $A$ having
 decidable equality, index each test by a pair $(i,a)\in I\times A$. The test contains a word
 precisely when the word has value $a$ at coordinate $i$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.7, Exercise 22.10, p. 431 (identity inner code). -/
def symbolTest (r : I × A) (w : I → A) : Bool := decide (w r.1 = r.2)

/-- **Bounded candidate set for symbol tests.** Let $C$ be a finite set of words on a finite
coordinate set with decidable alphabet equality. Suppose any choice of at most $d$ letters at
each coordinate contains at most $L$ words of $C$ that match everywhere. For any set $S$ of at
most $d$ words from $C$, call a symbol test positive if it contains a word of $S$. The words
of $C$ appearing only in positive tests form a set of size at most $L$, containing all of $S$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.7, Exercise 22.10, p. 431, asks for a separation conclusion
from zero-error list recovery with the identity inner code. Here it is the intermediate
candidate bound that is proved: the surviving columns include the selected set and number at
most $L$. -/
theorem symbolTest_candidates [Fintype I] (C S : Finset (I → A)) {d L : ℕ}
    (h : IsListRecoverable C 0 d L) (hS : S ⊆ C) (hs : S.card ≤ d) :
    let T := C.filter fun w ↦ ∀ i, (w i) ∈ S.image (fun v ↦ v i)
    S ⊆ T ∧ T.card ≤ L ∧ ∀ w ∈ C, w ∈ T ↔
      ∀ r, symbolTest r w = true → ∃ v ∈ S, symbolTest r v = true := by
  classical
  dsimp only
  refine ⟨fun v hv ↦ mem_filter.mpr ⟨hS hv, fun i ↦ mem_image_of_mem _ hv⟩,
    (isListRecoverable_zero_iff C d L).mp h _ (fun _ ↦ card_image_le.trans hs), ?_⟩
  intro w hw
  simp only [mem_filter, hw, true_and, symbolTest, decide_eq_true_eq, mem_image]
  constructor
  · rintro a ⟨i,b⟩ he
    obtain ⟨v,hv,hh⟩ := a i
    exact ⟨v,hv,hh.trans he⟩
  · intro a i; exact a (i,w i) rfl

/-- **Separation of a list of additional columns.** Let $C$ be a finite code on a finite
coordinate set with decidable equality on the alphabet. Assume every system of coordinate
lists of size at most $d$ admits at most $L$ matching codewords. Choose disjoint subsets
$S,T$ of $C$ with $|S|\le d$ and $|S|+|T|>L$. Some coordinate-symbol test includes a word
from $T$ while excluding every word from $S$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.7, Exercise 22.10, p. 431, uses $|S|=d$ and $|T|=L-d$ in its
definition. With at most $L$ list-recovery candidates, the conclusion proved here is for
$|S|\le d$ and $|S|+|T|>L$; it does not include the printed boundary $|S|+|T|=L$. -/
theorem exists_separating_symbolTest [Fintype I] (C S T : Finset (I → A)) {d L : ℕ}
    (h : IsListRecoverable C 0 d L) (hS : S ⊆ C) (hT : T ⊆ C) (hs : S.card ≤ d)
    (hdis : Disjoint S T) (hlt : L < S.card + T.card) :
    ∃ r, (∀ v ∈ S, symbolTest r v = false) ∧ ∃ w ∈ T, symbolTest r w = true := by
  classical
  obtain ⟨hsub, hcard, hc⟩ := symbolTest_candidates C S h hS hs
  by_contra! hn
  have hsub' : S ∪ T ⊆ C.filter (fun w ↦ ∀ i, w i ∈ S.image (fun v ↦ v i)) := by
    apply union_subset hsub
    intro w hw
    apply (hc w (hT hw)).mpr
    intro r hr
    by_contra! hno
    have hall : ∀ v ∈ S, symbolTest r v = false := by simpa using hno
    exact hn r hall w hw hr
  have := card_le_card hsub'
  rw [card_union_of_disjoint hdis] at this
  omega

end Cslib.CodingTheory.ListRecoveryTests
