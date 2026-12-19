/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-!
# Adversarial robustness of read-once repetition formulas

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions and error reduction, pp. 22–23; §3.5.4, pp. 68–69. Vadhan
discusses probabilistic error reduction. This deterministic cost certificate concerns corruptions
after leaf results are given, not independent errors or reused leaves.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.ReadOnceAmplifierCorruptionCost

/-- **Cost-labeled read-once formula.** A leaf stores a current bit and a nonnegative
integer price to flip it. Different leaf occurrences are independently editable. AND and OR
combine the outcomes of disjoint subtrees. No probabilistic assumption on bits is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions and error reduction, pp. 22–23; §3.5.4, pp. 68–69. Vadhan
amplifies randomized algorithms by repeated calls. This tree describes a deterministic
combination once the individual outcomes are known. -/
inductive Tree where
  | leaf (bit : Bool) (price : ℕ)
  | both (l r : Tree)
  | either (l r : Tree)

/-- **Realizable edited outcome.** At each leaf keep its bit for free or pay its price to
reverse it. An internal node combines both edited outcomes and adds the amounts spent. This
relation distinguishes costs actually achieved from a mere numerical lower bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions and error reduction, pp. 22–23; §3.5.4, pp. 68–69. The source
studies error probabilities of repetitions. This cost semantics is for adversarial edits of
completed leaf outcomes. -/
inductive Edit : Tree → Bool → ℕ → Prop
  | keep (b c) : Edit (.leaf b c) b 0
  | flip (b c) : Edit (.leaf b c) (!b) c
  | both {l r x y a b} : Edit l x a → Edit r y b → Edit (.both l r) (x && y) (a+b)
  | either {l r x y a b} : Edit l x a → Edit r y b → Edit (.either l r) (x || y) (a+b)

/-- **Cost without edits.** Evaluate the original tree's Boolean outcome. The result
can always be realized at price zero, even when other outcomes also cost zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions and error reduction, pp. 22–23; §3.5.4, pp. 68–69. The book
distinguishes outcomes of repeated trials. Evaluation of the supplied fixed formula is local. -/
def original : Tree → Bool
  | .leaf b _ => b
  | .both l r => original l && original r
  | .either l r => original l || original r

/-- **Minimum forcing cost by bottom-up recursion.** To force an AND true, pay both
true-forcing costs; to force it false, pay the cheaper false-forcing cost. OR reverses these
roles. Since the other subtree may be left untouched at price zero, the minimum rule does
not require both children to take a specified value.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions and error reduction, pp. 22–23; §3.5.4, pp. 68–69. The source
gives high-probability error reduction in a different model. This recurrence is the exact
adversarial edit cost for read-once formulas. -/
def price : Tree → Bool → ℕ
  | .leaf b c,t => if t=b then 0 else c
  | .both l r,true => price l true+price r true
  | .both l r,false => min (price l false) (price r false)
  | .either l r,true => min (price l true) (price r true)
  | .either l r,false => price l false+price r false

/-- **A forcing budget works exactly at the computed threshold.** For any finite read-once
Boolean formula built with AND and OR and with fixed bits and integer change prices, a target
can be reached within a given budget iff its recursively computed price fits that budget.
In particular a budget below the opposite bit's price is a robustness certificate. Reused
physical outcomes at separate leaves need not obey this rule, because their edits would be
coupled rather than independent choices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions and error reduction, pp. 22–23; §3.5.4, pp. 68–69. Vadhan
discusses independent randomized repetitions. This tight threshold with an attaining edit follows
here from disjointness of leaf occurrences. -/
theorem threshold (T : Tree) (b : Bool) (budget : ℕ) :
    (∃ c ≤ budget, Edit T b c) ↔ price T b ≤ budget := by
  have keep (t : Tree) : Edit t (original t) 0 := by
    induction t with
    | leaf x c => exact Edit.keep x c
    | both l r il ir => exact il.both ir
    | either l r il ir => exact il.either ir
  have bound {t b c} (h : Edit t b c) : price t b ≤ c := by
    induction h with
    | keep b c => simp [price]
    | flip b c => cases b <;> simp [price]
    | @both l r x y a c hl hr il ir => cases x <;> cases y <;> simp [price] at * <;> omega
    | @either l r x y a c hl hr il ir => cases x <;> cases y <;> simp [price] at * <;> omega
  have attain (t : Tree) (x : Bool) : Edit t x (price t x) := by
    induction t generalizing x with
    | leaf b c => by_cases e : x=b
                  · subst x; simpa [price] using Edit.keep b c
                  · have bit : x= !b := by cases x <;> cases b <;> simp_all
                    rw [bit]; cases b <;> exact Edit.flip _ _
    | both l r il ir => cases x with
      | true => exact (il true).both (ir true)
      | false => by_cases le : price l false ≤ price r false
                 · simpa [price,le] using (il false).both (keep r)
                 · simpa [price,min_eq_right (le_of_not_ge le)] using (keep l).both (ir false)
    | either l r il ir => cases x with
      | false => exact (il false).either (ir false)
      | true => by_cases le : price l true ≤ price r true
                · simpa [price,le] using (il true).either (keep r)
                · simpa [price,min_eq_right (le_of_not_ge le)] using (keep l).either (ir true)
  exact ⟨fun ⟨c,h,e⟩ ↦ (bound e).trans h,fun h ↦ ⟨_,h,attain T b⟩⟩

end MathlibExt.Combinatorics.ReadOnceAmplifierCorruptionCost
