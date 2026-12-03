/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Algorithms.Lean.DataStructures.FibonacciHeap.Marked
import CSLibExt.Algorithms.Lean.DataStructures.FibonacciHeap.MarkedAmortized

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkedFibonacci

private def empty : Heap Nat := Heap.empty 0

private def seed : Heap Nat :=
  ((((((((empty.insert 1 1).insert 2 2).insert 3 3).insert 4 4).insert 5 5).insert 6 6).insert
    7 7).insert 8 8).insert 0 0

private def binomial : Heap Nat := seed.extract.1
private def firstCut : Heap Nat := (binomial.decrease 6 0).1
private def secondCut : Heap Nat := (firstCut.decrease 7 0).1

-- Empty and singleton extraction both charge for the header and leave no live node.
example : empty.extract.2 = 1 ∧ empty.extract.1.live = ∅ := by decide
example : (empty.insert 0 4).extract.2 = 1 ∧ (empty.insert 0 4).extract.1.live = ∅ ∧
    (empty.insert 0 4).extract.1.minimum = none := by decide

-- Eight pending roots cause seven collisions, and four bins are scanned.
example : seed.extract.2 = 40 ∧ binomial.roots = [1] ∧ binomial.children 1 = [2, 3, 5] ∧
    binomial.children 5 = [6, 7] := by decide

-- A decrease to the parent's key is noncutting; the cached root remains the same.
example : (binomial.decrease 6 5).2 = 0 ∧ (binomial.decrease 6 5).1.minimum = some 1 ∧
    (binomial.decrease 6 5).1.parent 6 = some 5 := by decide

private def header (h : Heap Nat) (x : Nat) : Heap Nat :=
  let key := Function.update h.key x 0
  { h with key := key, minimum := Heap.cheaper key h.minimum (some x) }

private def afterFirst : Heap Nat :=
  let h := (header binomial 6).cut 6 5
  { h with marked := insert 5 h.marked }

private def afterSecond : Heap Nat := ((header afterFirst 7).cut 7 5).cut 5 1

private theorem decreaseCut (h : Heap Nat) (x p : Nat) (hp : h.parent x = some p)
    (strict : 0 < h.key p) :
    h.decrease x 0 = ((((header h x).cut x p).cascade p).1,
      (((header h x).cut x p).cascade p).2 + 1) := by
  simp [Heap.decrease, hp, strict, header]

private theorem cascadeStopRoot (h : Heap Nat) (x : Nat) (hp : h.parent x = none) :
    h.cascade x = (h, 0) := by
  rw [Heap.cascade.eq_def, hp]

private theorem cascadeMark (h : Heap Nat) (x p : Nat) (hp : h.parent x = some p)
    (hm : x ∉ h.marked) : h.cascade x = ({ h with marked := insert x h.marked }, 0) := by
  rw [Heap.cascade.eq_def, hp]
  simp [hm]

private theorem cascadeCut (h : Heap Nat) (x p : Nat) (hp : h.parent x = some p)
    (hm : x ∈ h.marked) : h.cascade x =
      (((h.cut x p).cascade p).1, ((h.cut x p).cascade p).2 + 1) := by
  conv_lhs => rw [Heap.cascade.eq_def, hp]
  simp only [dite_eq_left hm]

private theorem firstCut_eq : binomial.decrease 6 0 = (afterFirst, 1) := by
  rw [decreaseCut binomial 6 5 (by decide) (by decide)]
  rw [cascadeMark ((header binomial 6).cut 6 5) 5 1 (by decide) (by decide)]
  rfl

private theorem secondCut_eq : firstCut.decrease 7 0 = (afterSecond, 2) := by
  unfold firstCut
  rw [firstCut_eq, decreaseCut afterFirst 7 5 (by decide) (by decide)]
  rw [cascadeCut ((header afterFirst 7).cut 7 5) 5 1 (by decide) (by decide)]
  change ((afterSecond.cascade 1).1, (afterSecond.cascade 1).2 + 1 + 1) = (afterSecond, 2)
  rw [cascadeStopRoot afterSecond 1 (by decide)]

-- A first loss marks the attached parent; a second loss cuts and unmarks it.
example : (binomial.decrease 6 0).2 = 1 ∧ 5 ∈ firstCut.marked ∧ firstCut.parent 5 = some 1 ∧
    firstCut.minimum = some 6 := by
  unfold firstCut
  rw [firstCut_eq]
  decide
example : (firstCut.decrease 7 0).2 = 2 ∧ 5 ∉ secondCut.marked ∧ secondCut.parent 5 = none ∧
    secondCut.children 1 = [2, 3] := by
  unfold secondCut
  rw [secondCut_eq]
  decide

-- A single surviving input of rank three fills only the last of four bins.
example : firstCut.extract.2 = 12 ∧ firstCut.extract.1.roots = [1] := by
  unfold firstCut
  rw [firstCut_eq]
  decide

private def left : Heap Nat := empty.insert 0 4
private def right : Heap Nat := empty.insert 1 2

private theorem left_history : History true left 1 1 3 :=
  .next (.empty 0) (Or.inl rfl) (.insert empty 0 4 (by decide))

private theorem right_history : History true right 1 1 3 :=
  .next (.empty 0) (Or.inl rfl) (.insert empty 1 2 (by decide))

private theorem meld_history : History true (left.meld right) 3 2 8 :=
  .meld rfl left_history right_history (by decide)

example : (left.meld right).minimum = some 1 ∧ (left.meld right).live = {0, 1} := by decide

-- Instantiate the public bound on a history that consumes both nonempty inputs.
example : ∃ C : Nat, 8 ≤ C * (3 + 2 * (2 : Nat).log2) := by
  obtain ⟨C, bound⟩ := rank_and_amortized_costs
  exact ⟨C, (bound meld_history).2.2.2⟩

end Cslib.Algorithms.Lean.MarkedFibonacci
