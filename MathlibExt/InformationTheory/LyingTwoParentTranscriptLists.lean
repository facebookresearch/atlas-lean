/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Robust parent-hit lists for mixed transcripts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, pp. 162–163. Vadhan asks for queries whose replies can come from either secret.
Here the question table and transcript are fixed, the two parents are distinct, and adversarial
corruptions are charged. No efficient list-finding algorithm is attributed to the book.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.LyingTwoParentTranscriptLists
open Finset
variable {X I A : Type*} [Fintype I] [DecidableEq A]

/-- **Least number of forced lies for a parent pair.** The two parents can switch
responsibility freely between coordinates. A position costs one only when neither proposed
parent supplied its reported symbol. Equal answer values across different questions carry
no extra restrictions. The alphabet may be nonbinary.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, pp. 162–163. Vadhan's two-secret exercise allows a reply from either secret.
This discrepancy count adds explicit corruptions to that per-question model. -/
def lies (answer : X → I → A) (z : I → A) (x y : X) :=
  #{i : I | answer x i ≠ z i ∧ answer y i ≠ z i}

/-- **The double mismatch count is attained.** For two candidate parents and a fixed
finite transcript, it is possible to select a parent separately at every question and pay
at most $r$ changes iff the forced double mismatches number at most $r$. No consistency
between the choices of parent at different coordinates is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, pp. 162–163. The source asks about recovering a secret from mixed replies.
This statement instead tests the feasibility of a given parent pair with a lie allowance. -/
theorem feasible (answer : X → I → A) (z : I → A) (x y : X) (r : ℕ) :
    (∃ b : I → Bool,#{i : I | (if b i then answer x i else answer y i) ≠ z i} ≤ r) ↔
      lies answer z x y ≤ r := by
  constructor
  · rintro ⟨b,h⟩; apply le_trans (card_le_card (t := univ.filter
      (fun i ↦ (if b i then answer x i else answer y i) ≠ z i)) ?_) h
    intro i hi; have m := (mem_filter.mp hi).2; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    cases b i <;> simp [m.1,m.2]
  · intro h; refine ⟨fun i ↦ decide (answer x i=z i),?_⟩
    have eq : univ.filter (fun i ↦
        (if decide (answer x i=z i) then answer x i else answer y i) ≠ z i)=
        univ.filter (fun i ↦ answer x i ≠ z i ∧ answer y i ≠ z i) := by
      ext i; by_cases u : answer x i=z i <;> simp [u]
    simpa only [eq,lies] using h

/-- **A list's breakdown threshold is attained outside the list.** Assume a finite
secret set and distinct parents. A list is guaranteed to contain at least one parent for
every transcript explanation within budget exactly when no outside pair has double-mismatch
count at most that budget. If any outside pair exists, the minimum count there is a sharp
threshold: it certifies every smaller budget and an explicit outside pair defeats the
list already at equality. If no such pair exists the guarantee holds at every budget.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, pp. 162–163. Problem 5.7 seeks an efficient question family. This exact
transcript-specific certificate assumes a supplied family and makes no algorithmic
query-complexity claim. -/
theorem threshold [Fintype X] [DecidableEq X] (answer : X → I → A) (z : I → A) (L : Finset X) :
    let safe := fun r : ℕ ↦ ∀ x y,x ≠ y → (∃ b : I → Bool,
      #{i : I | (if b i then answer x i else answer y i) ≠ z i} ≤ r) → x ∈ L ∨ y ∈ L
    let outside := (univ : Finset (X × X)).filter (fun e ↦ e.1 ≠ e.2 ∧ e.1 ∉ L ∧ e.2 ∉ L)
    (outside=∅ → ∀ r,safe r) ∧ (∀ h : outside.Nonempty,
      let scores := outside.image (fun e ↦ lies answer z e.1 e.2)
      let first := scores.min' (h.image _)
      (∀ r,safe r ↔ r < first) ∧ ∃ e ∈ outside,lies answer z e.1 e.2=first) := by
  classical
  intro safe outside
  have test r : safe r ↔ ∀ e ∈ outside,r < lies answer z e.1 e.2 := by
    constructor
    · intro s e he; obtain ⟨ne,x,y⟩ := (mem_filter.mp he).2
      by_contra! le; exact (s _ _ ne ((feasible ..).mpr le)).elim x y
    · intro all x y ne hit; by_contra! bad
      exact (not_lt_of_ge ((feasible ..).mp hit)) (all (x,y) (mem_filter.mpr ⟨mem_univ _,ne,bad⟩))
  refine ⟨fun empty r ↦ (test r).mpr (by simp [empty]),?_⟩
  intro h scores first; obtain ⟨e,he,eq⟩ := mem_image.mp (min'_mem scores (h.image _))
  refine ⟨?_,e,he,eq⟩; intro r; rw [test]; constructor
  · intro all; exact (all e he).trans_eq eq
  · intro lt d hd; exact lt.trans_le (min'_le scores _ (mem_image_of_mem _ hd))

end MathlibExt.InformationTheory.LyingTwoParentTranscriptLists
