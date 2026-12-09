/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Pairing_Heap/Pairing_Heap_List1.thy` (Archive of Formal Proofs, entry `Pairing Heap`, https://isa-afp.org/entries/Pairing_Heap.html):
Copyright (c) 2016 Tobias Nipkow. All rights reserved.
Licensed under the BSD License.
Authors: Tobias Nipkow
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.PriorityQueueSpec
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.List.Induction
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Tactic.ByCases
import Mathlib.Tactic.Cases

/-!
# Pairing heap with child lists and direct merge

A heap is `Heap.empty` or `Heap.hp x hs`, where `x` is the label and
`hs` is the list of child heaps. For linearly ordered labels, `merge`
returns the other heap when either argument is `.empty`; for
`.hp x hsx` and `.hp y hsy`, it returns `.hp x (.hp y hsy :: hsx)` if
`x < y`, and `.hp y (.hp x hsx :: hsy)` otherwise. `insert x h` is
`merge (.hp x []) h`.

`pass1` merges adjacent pairs and leaves `[]` and a singleton list
unchanged. `pass2` is the right fold with `merge` defined by
`pass2 [] = .empty` and `pass2 (h :: hs) = merge h (pass2 hs)`.
`mergePairs` maps `[]` to `.empty`, `[h]` to `h`, and
`h1 :: h2 :: hs` to `merge (merge h1 h2) (mergePairs hs)`. Deletion
is `delMin .empty = .empty` and
`delMin (.hp x hs) = pass2 (pass1 hs)`, discarding `x`; `getMin` is
`Option`-valued, with `none` on `.empty` and `some x` on `.hp x hs`.

`pheap .empty` is `True`. `pheap (.hp x hs)` requires, for every
child, that `x` be at most every element of that child's multiset
and that the child satisfy `pheap`; it imposes no condition excluding
empty children. Heap order is nevertheless assumed by the leastness
results: `getMin_le` and `getMin_isLeast` both assume `pheap`.

This file proves `pass2 (pass1 hs) = mergePairs hs`; preservation of
`pheap` by `merge`, `mergePairs`, `insert`, and `delMin` under the
hypotheses stated for each theorem; multiset equations for `merge`,
`insert`, `mergePairs`, and `delMin`; and membership, leastness, and
definedness results for `getMin`. It also proves that the heap
operations satisfy `PriorityQueueMergeSpec` and `PriorityQueueSpec`.
No amortized complexity analysis is included.

References: T. Nipkow, "Pairing Heap", Archive of Formal Proofs
(2016, BSD), `thys/Pairing_Heap/Pairing_Heap_List1.thy`
(https://isa-afp.org/entries/Pairing_Heap.html); T. Nipkow (ed.),
*Functional Data Structures and Algorithms: A Proof Assistant
Approach*, ACM Books, 2025, Chapter 23, §23.1 (pp. 257–264), for a
textbook treatment of pairing heaps. Names follow the terminology of
the cited formalization where that aids traceability.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean
namespace PairingHeap
namespace List1

variable {α : Type u}

/-- A heap over `α : Type u`, with constructors `empty` and
`hp x hs`, where `x : α` and `hs : List (Heap α)` is the list of child
heaps. (T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `heap`.) -/
inductive Heap (α : Type u) where
  | empty : Heap α
  | hp : α → List (Heap α) → Heap α

/-- The number of `hp` nodes in a heap, defined by
`sizeHeap .empty = 0` and
`sizeHeap (.hp x hs) = 1 + (hs.map sizeHeap).sum`. -/
def sizeHeap : Heap α → ℕ
  | .empty => 0
  | .hp _ hs => 1 + (hs.map sizeHeap).sum

theorem sizeHeap_empty : sizeHeap (Heap.empty : Heap α) = 0 := by simp [sizeHeap]

theorem sizeHeap_hp (x : α) (hs : List (Heap α)) :
    sizeHeap (.hp x hs) = 1 + (hs.map sizeHeap).sum := by simp [sizeHeap]

theorem sizeHeap_le_sum_of_mem {hs : List (Heap α)} {h : Heap α}
    (hh : h ∈ hs) : sizeHeap h ≤ (hs.map sizeHeap).sum := by
  induction hs with
  | nil => simp at hh
  | cons h' hs ih =>
    simp only [List.mem_cons] at hh
    simp only [List.map_cons, List.sum_cons]
    rcases hh with rfl | hh
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih hh) (Nat.le_add_left _ _)

theorem sizeHeap_lt_of_mem {hs : List (Heap α)} {h : Heap α} (x : α)
    (hh : h ∈ hs) : sizeHeap h < sizeHeap (.hp x hs) := by
  have hle := sizeHeap_le_sum_of_mem hh
  rw [sizeHeap_hp]
  omega

/-- Induction on heaps: for a predicate `P : Heap α → Prop`, if
`P .empty` and, for every `x` and `hs`,
`(∀ h' ∈ hs, P h') → P (.hp x hs)`, then `P h` for every heap `h`. -/
theorem Heap_ind {P : Heap α → Prop}
    (empty : P .empty)
    (step : ∀ (x : α) (hs : List (Heap α)), (∀ h ∈ hs, P h) → P (.hp x hs))
    (h : Heap α) : P h := by
  have key : ∀ n : ℕ, ∀ h : Heap α, sizeHeap h ≤ n → P h := by
    intro n
    induction n with
    | zero =>
      intro h hh
      cases h with
      | empty => exact empty
      | hp x hs =>
        rw [sizeHeap_hp] at hh
        omega
    | succ n ih =>
      intro h hh
      cases h with
      | empty => exact empty
      | hp x hs =>
        apply step
        intro h' hh'
        apply ih
        have hlt := sizeHeap_lt_of_mem x hh'
        have hsz := sizeHeap_hp x hs
        omega
  exact key (sizeHeap h) h le_rfl

/-- The multiset of labels of a heap, defined by
`msetHeap .empty = 0` and
`msetHeap (.hp x hs) = {x} + (hs.map msetHeap).sum`.
(T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `mset_heap`.) -/
def msetHeap : Heap α → Multiset α
  | .empty => 0
  | .hp x hs => {x} + (hs.map msetHeap).sum

theorem msetHeap_empty : msetHeap (Heap.empty : Heap α) = 0 := by simp [msetHeap]

theorem msetHeap_hp (x : α) (hs : List (Heap α)) :
    msetHeap (.hp x hs) = {x} + (hs.map msetHeap).sum := by simp [msetHeap]

/-- Heap order for a linearly ordered `α`: `pheap .empty` is
`True`, and `pheap (.hp x hs)` is
`∀ h ∈ hs, (∀ y ∈ msetHeap h, x ≤ y) ∧ pheap h`. It imposes no
condition excluding empty children. (T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `pheap`.) -/
def pheap [LinearOrder α] : Heap α → Prop
  | .empty => True
  | .hp x hs => ∀ h ∈ hs, (∀ y ∈ msetHeap h, x ≤ y) ∧ pheap h

theorem pheap_empty [LinearOrder α] : pheap (Heap.empty : Heap α) ↔ True := by
  simp [pheap]

theorem pheap_hp [LinearOrder α] (x : α) (hs : List (Heap α)) :
    pheap (.hp x hs) ↔ ∀ h ∈ hs, (∀ y ∈ msetHeap h, x ≤ y) ∧ pheap h := by
  simp [pheap]

/-- For a list `hs` of heaps and a label `z`, if
`z ∈ (hs.map msetHeap).sum`, then `∃ h ∈ hs, z ∈ msetHeap h`. -/
theorem mem_msetHeap_map {hs : List (Heap α)} {z : α}
    (hz : z ∈ (hs.map msetHeap).sum) : ∃ h ∈ hs, z ∈ msetHeap h := by
  induction hs with
  | nil => simp at hz
  | cons h hs ih =>
    simp only [List.map_cons, List.sum_cons, Multiset.mem_add] at hz
    rcases hz with hz | hz
    · exact ⟨h, List.mem_cons_self, hz⟩
    · obtain ⟨h', hh', hz'⟩ := ih hz
      exact ⟨h', List.mem_cons_of_mem _ hh', hz'⟩

/-- The `Option`-valued root label of a heap, defined by
`getMin .empty = none` and `getMin (.hp x hs) = some x` for every
`hs`. (T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `get_min`; the `none` case is the
totalization here.) -/
def getMin : Heap α → Option α
  | .empty => none
  | .hp x _ => some x

theorem getMin_empty : getMin (Heap.empty : Heap α) = none := rfl

theorem getMin_hp (x : α) (hs : List (Heap α)) :
    getMin (.hp x hs) = some x := rfl

/-- Direct merge for a linearly ordered `α`, defined by
`merge .empty h = h`, `merge h .empty = h`, and
`merge (.hp x hsx) (.hp y hsy) = if x < y then .hp x (.hp y hsy :: hsx)
else .hp y (.hp x hsx :: hsy)`. (T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `merge`.) -/
def merge [LinearOrder α] : Heap α → Heap α → Heap α
  | .empty, h => h
  | h, .empty => h
  | .hp x hsx, .hp y hsy =>
    if x < y then .hp x (.hp y hsy :: hsx) else .hp y (.hp x hsx :: hsy)

theorem merge_empty_left [LinearOrder α] (h : Heap α) : merge .empty h = h := rfl

theorem merge_empty_right [LinearOrder α] (h : Heap α) : merge h .empty = h := by
  cases h <;> rfl

theorem merge_hp_hp_pos [LinearOrder α] {x y : α} {hsx hsy : List (Heap α)}
    (h : x < y) :
    merge (.hp x hsx) (.hp y hsy) = .hp x (.hp y hsy :: hsx) := by
  simp [merge, h]

theorem merge_hp_hp_neg [LinearOrder α] {x y : α} {hsx hsy : List (Heap α)}
    (h : ¬ x < y) :
    merge (.hp x hsx) (.hp y hsy) = .hp y (.hp x hsx :: hsy) := by
  simp [merge, h]

/-- Insertion for a linearly ordered `α`, defined by
`insert x h = merge (.hp x []) h`. (T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `insert`.) -/
def insert [LinearOrder α] (x : α) (h : Heap α) : Heap α := merge (.hp x []) h

theorem insert_eq [LinearOrder α] (x : α) (h : Heap α) :
    insert x h = merge (.hp x []) h := rfl

/-- The adjacent-pair pass for a linearly ordered `α`, defined
by `pass1 [] = []`, `pass1 [h] = [h]`, and
`pass1 (h1 :: h2 :: hs) = merge h1 h2 :: pass1 hs`.
(T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `pass1`.) -/
def pass1 [LinearOrder α] : List (Heap α) → List (Heap α)
  | h1 :: h2 :: hs => merge h1 h2 :: pass1 hs
  | hs => hs

theorem pass1_nil [LinearOrder α] : pass1 ([] : List (Heap α)) = [] := rfl

theorem pass1_single [LinearOrder α] (h : Heap α) : pass1 [h] = [h] := rfl

theorem pass1_cons2 [LinearOrder α] (h1 h2 : Heap α) (hs : List (Heap α)) :
    pass1 (h1 :: h2 :: hs) = merge h1 h2 :: pass1 hs := rfl

/-- The right fold with `merge` for a linearly ordered `α`,
defined by `pass2 [] = .empty` and
`pass2 (h :: hs) = merge h (pass2 hs)`. (T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `pass2`.) -/
def pass2 [LinearOrder α] : List (Heap α) → Heap α
  | [] => .empty
  | h :: hs => merge h (pass2 hs)

theorem pass2_nil [LinearOrder α] : pass2 ([] : List (Heap α)) = .empty := rfl

theorem pass2_cons [LinearOrder α] (h : Heap α) (hs : List (Heap α)) :
    pass2 (h :: hs) = merge h (pass2 hs) := rfl

/-- Pair merging for a linearly ordered `α`, defined by
`mergePairs [] = .empty`, `mergePairs [h] = h`, and
`mergePairs (h1 :: h2 :: hs) = merge (merge h1 h2) (mergePairs hs)`.
(T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `merge_pairs`.) -/
def mergePairs [LinearOrder α] : List (Heap α) → Heap α
  | [] => .empty
  | [h] => h
  | h1 :: h2 :: hs => merge (merge h1 h2) (mergePairs hs)

theorem mergePairs_nil [LinearOrder α] :
    mergePairs ([] : List (Heap α)) = .empty := rfl

theorem mergePairs_single [LinearOrder α] (h : Heap α) : mergePairs [h] = h := rfl

theorem mergePairs_cons2 [LinearOrder α] (h1 h2 : Heap α) (hs : List (Heap α)) :
    mergePairs (h1 :: h2 :: hs) = merge (merge h1 h2) (mergePairs hs) := rfl

/-- Deletion of the root for a linearly ordered `α`, defined by
`delMin .empty = .empty` and `delMin (.hp x hs) = pass2 (pass1 hs)`.
The node label `x` is discarded. (T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `del_min`.) -/
def delMin [LinearOrder α] : Heap α → Heap α
  | .empty => .empty
  | .hp _ hs => pass2 (pass1 hs)

theorem delMin_empty [LinearOrder α] : delMin (Heap.empty : Heap α) = .empty := rfl

theorem delMin_hp [LinearOrder α] (x : α) (hs : List (Heap α)) :
    delMin (.hp x hs) = pass2 (pass1 hs) := rfl

/-- For every list `hs` of heaps over a linearly ordered `α`,
`pass2 (pass1 hs) = mergePairs hs`.
(T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `pass12_merge_pairs`.) -/
theorem pass12_mergePairs [LinearOrder α] (hs : List (Heap α)) :
    pass2 (pass1 hs) = mergePairs hs := by
  induction hs using List.twoStepInduction with
  | nil => rfl
  | singleton h =>
    rw [pass1_single, pass2_cons, pass2_nil, merge_empty_right,
      mergePairs_single]
  | cons_cons h1 h2 hs ih _ =>
    rw [pass1_cons2, pass2_cons, ih, mergePairs_cons2]

/-- For every heap `h`, `msetHeap h = 0 ↔ h = .empty`.
(T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `mset_heap_empty_iff`.) -/
theorem msetHeap_empty_iff (h : Heap α) : msetHeap h = 0 ↔ h = .empty := by
  cases h with
  | empty => simp [msetHeap_empty]
  | hp x hs =>
    constructor
    · intro hcontra
      have hc := congrArg Multiset.card hcontra
      simp only [msetHeap_hp, Multiset.card_add, Multiset.card_singleton,
        Multiset.card_zero] at hc
      omega
    · intro hcontra
      simp at hcontra

/-- For heaps `h1` and `h2` over a linearly ordered `α`, if
`pheap h1` and `pheap h2`, then `pheap (merge h1 h2)`.
(T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `pheap_merge`.) -/
theorem pheap_merge [LinearOrder α] {h1 h2 : Heap α} (hp1 : pheap h1)
    (hp2 : pheap h2) : pheap (merge h1 h2) := by
  cases h1 with
  | empty => rw [merge_empty_left]; exact hp2
  | hp x hsx =>
    cases h2 with
    | empty => rw [merge_empty_right]; exact hp1
    | hp y hsy =>
      have hp1' := (pheap_hp x hsx).mp hp1
      have hp2' := (pheap_hp y hsy).mp hp2
      by_cases hc : x < y
      · rw [merge_hp_hp_pos hc, pheap_hp]
        intro h hh
        simp only [List.mem_cons] at hh
        rcases hh with rfl | hh
        · refine ⟨?_, hp2⟩
          intro z hz
          rw [msetHeap_hp] at hz
          rw [Multiset.mem_add] at hz
          rcases hz with hz | hz
          · rw [Multiset.mem_singleton] at hz
            subst hz
            exact le_of_lt hc
          · obtain ⟨h', hh', hzm⟩ := mem_msetHeap_map hz
            have hyz := (hp2' h' hh').1 z hzm
            exact le_trans (le_of_lt hc) hyz
        · exact hp1' h hh
      · rw [merge_hp_hp_neg hc, pheap_hp]
        intro h hh
        simp only [List.mem_cons] at hh
        rcases hh with rfl | hh
        · refine ⟨?_, hp1⟩
          intro z hz
          rw [msetHeap_hp] at hz
          rw [Multiset.mem_add] at hz
          rcases hz with hz | hz
          · rw [Multiset.mem_singleton] at hz
            subst hz
            exact le_of_not_gt hc
          · obtain ⟨h', hh', hzm⟩ := mem_msetHeap_map hz
            have hxz := (hp1' h' hh').1 z hzm
            exact le_trans (le_of_not_gt hc) hxz
        · exact hp2' h hh

/-- For a list `hs` of heaps over a linearly ordered `α`, if
`∀ h ∈ hs, pheap h`, then `pheap (mergePairs hs)`.
(T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `pheap_merge_pairs`.) -/
theorem pheap_mergePairs [LinearOrder α] {hs : List (Heap α)}
    (hall : ∀ h ∈ hs, pheap h) : pheap (mergePairs hs) := by
  induction hs using List.twoStepInduction with
  | nil => simp [mergePairs, pheap]
  | singleton h =>
    rw [mergePairs_single]
    exact hall h List.mem_cons_self
  | cons_cons h1 h2 hs ih _ =>
    rw [mergePairs_cons2]
    apply pheap_merge _ (ih (fun h hh =>
      hall h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hh))))
    apply pheap_merge
    · exact hall h1 (by simp)
    · exact hall h2 (by simp)

/-- For a label `x` and a heap `h` over a linearly ordered `α`,
if `pheap h`, then `pheap (insert x h)`.
(T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `pheap_insert`.) -/
theorem pheap_insert [LinearOrder α] {x : α} {h : Heap α} (hp : pheap h) :
    pheap (insert x h) := by
  rw [insert_eq]
  apply pheap_merge _ hp
  simp [pheap]

/-- For a heap `h` over a linearly ordered `α`, if `pheap h`,
then `pheap (delMin h)`. (T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `pheap_del_min`.) -/
theorem pheap_delMin [LinearOrder α] {h : Heap α} (hp : pheap h) :
    pheap (delMin h) := by
  cases h with
  | empty => simp [delMin, pheap]
  | hp x hs =>
    rw [delMin_hp, pass12_mergePairs]
    apply pheap_mergePairs
    intro h hh
    have hp' := (pheap_hp x hs).mp hp
    exact (hp' h hh).2

/-- For every two heaps `h1` and `h2` over a linearly ordered
`α`, `msetHeap (merge h1 h2) = msetHeap h1 + msetHeap h2`.
(T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `mset_merge`.) -/
theorem mset_merge [LinearOrder α] (h1 h2 : Heap α) :
    msetHeap (merge h1 h2) = msetHeap h1 + msetHeap h2 := by
  cases h1 with
  | empty => simp [merge, msetHeap]
  | hp x hsx =>
    cases h2 with
    | empty => simp [merge, msetHeap]
    | hp y hsy =>
      by_cases hc : x < y
      · rw [merge_hp_hp_pos hc]
        simp only [msetHeap_hp, List.map_cons, List.sum_cons]
        ac_rfl
      · rw [merge_hp_hp_neg hc]
        simp only [msetHeap_hp, List.map_cons, List.sum_cons]
        ac_rfl

/-- For every label `a` and heap `h` over a linearly ordered
`α`, `msetHeap (insert a h) = {a} + msetHeap h`.
(T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `mset_insert`.) -/
theorem mset_insert [LinearOrder α] (a : α) (h : Heap α) :
    msetHeap (insert a h) = {a} + msetHeap h := by
  rw [insert_eq, mset_merge]
  simp [msetHeap]

/-- For every list `hs` of heaps over a linearly ordered `α`,
`msetHeap (mergePairs hs) = (hs.map msetHeap).sum`.
(T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `mset_merge_pairs`.) -/
theorem mset_mergePairs [LinearOrder α] (hs : List (Heap α)) :
    msetHeap (mergePairs hs) = (hs.map msetHeap).sum := by
  induction hs using List.twoStepInduction with
  | nil => simp [mergePairs, msetHeap]
  | singleton h => simp [mergePairs]
  | cons_cons h1 h2 hs ih _ =>
    rw [mergePairs_cons2, mset_merge, mset_merge, ih]
    simp only [List.map_cons, List.sum_cons]
    ac_rfl

/-- For a heap `h` and a label `x`, if `getMin h = some x`,
then `x ∈ msetHeap h`. (T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `get_min_in`.) -/
theorem getMin_mem (h : Heap α) (x : α) (hx : getMin h = some x) :
    x ∈ msetHeap h := by
  cases h with
  | empty => simp [getMin] at hx
  | hp y hs =>
    simp only [getMin, Option.some.injEq] at hx
    subst hx
    simp [msetHeap]

/-- For a heap `h` and labels `x` and `y` over a linearly
ordered `α`, if `getMin h = some x`, `pheap h`, and
`y ∈ msetHeap h`, then `x ≤ y`. (T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `get_min_min`.) -/
theorem getMin_le [LinearOrder α] (h : Heap α) (x y : α) (hx : getMin h = some x)
    (hp : pheap h) (hy : y ∈ msetHeap h) : x ≤ y := by
  cases h with
  | empty => simp [getMin] at hx
  | hp z hs =>
    simp only [getMin, Option.some.injEq] at hx
    subst hx
    have hp' := (pheap_hp z hs).mp hp
    rw [msetHeap_hp] at hy
    rw [Multiset.mem_add] at hy
    rcases hy with hy | hy
    · rw [Multiset.mem_singleton] at hy
      subst hy
      exact le_refl _
    · obtain ⟨h', hh', hzm⟩ := mem_msetHeap_map hy
      exact (hp' h' hh').1 y hzm

/-- For a heap `h` and a label `x` over a linearly ordered `α`,
if `getMin h = some x` and `pheap h`, then
`IsLeast {y | y ∈ msetHeap h} x`. (T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`.) -/
theorem getMin_isLeast [LinearOrder α] (h : Heap α) (x : α)
    (hx : getMin h = some x) (hp : pheap h) :
    IsLeast {y | y ∈ msetHeap h} x := by
  refine ⟨getMin_mem h x hx, ?_⟩
  intro y hy
  exact getMin_le h x y hx hp hy

/-- For a heap `h`, if `msetHeap h ≠ 0`, then
`∃ x, getMin h = some x`. No heap-order hypothesis is assumed. -/
theorem getMin_defined (h : Heap α) (hne : msetHeap h ≠ 0) :
    ∃ x, getMin h = some x := by
  cases h with
  | empty => simp [msetHeap] at hne
  | hp x hs => exact ⟨x, rfl⟩

/-- For a heap `h` and a label `x` over a linearly ordered `α`,
if `getMin h = some x`, then
`msetHeap (delMin h) = msetHeap h - {x}`.
(T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `mset_del_min`.) -/
theorem mset_delMin [LinearOrder α] {h : Heap α} {x : α}
    (hx : getMin h = some x) :
    msetHeap (delMin h) = msetHeap h - {x} := by
  cases h with
  | empty => simp [getMin] at hx
  | hp y hs =>
    simp only [getMin, Option.some.injEq] at hx
    subst hx
    rw [delMin_hp, pass12_mergePairs, mset_mergePairs, msetHeap_hp,
      Multiset.singleton_add, Multiset.sub_singleton, Multiset.erase_cons_head]

/-- The emptiness predicate: `isEmpty h` is `h = .empty`.
(T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `pairing: Priority_Queue_Merge`.) -/
def isEmpty : Heap α → Prop := fun h => h = .empty

/-- `PriorityQueueMergeSpec` holds for a linearly ordered `α`
on the carrier `Heap α`, with empty heap `Heap.empty`, emptiness
predicate `isEmpty`, operations `merge`, `insert`, `delMin`, and
`getMin`, invariant `pheap`, and abstraction `msetHeap`. The
specification includes the definedness clause
`∀ q, pheap q → msetHeap q ≠ 0 → ∃ x, getMin q = some x`.
(T. Nipkow, "Pairing Heap", AFP 2016, `Pairing_Heap_List1.thy`,
`pairing: Priority_Queue_Merge`; the definedness clause is derived
here.) -/
theorem priority_queue_merge_locale [LinearOrder α] :
    PriorityQueueMergeSpec (Heap.empty : Heap α) isEmpty merge insert delMin getMin
      pheap msetHeap := by
  unfold PriorityQueueMergeSpec
  refine ⟨msetHeap_empty, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h _
    exact (msetHeap_empty_iff h).symm
  · intro x h hp
    rw [mset_insert x h]
    exact add_comm _ _
  · intro h x hp _ hx
    exact mset_delMin hx
  · intro h x hp _ hx
    exact getMin_isLeast h x hx hp
  · intro h _ hne
    exact getMin_defined h hne
  · simp [pheap]
  · intro x h hp
    exact pheap_insert hp
  · intro h hp _
    exact pheap_delMin hp
  · intro h1 h2 hp1 hp2
    exact mset_merge h1 h2
  · intro h1 h2 hp1 hp2
    exact pheap_merge hp1 hp2

/-- `PriorityQueueSpec` holds for a linearly ordered `α` on the
carrier `Heap α`, with empty heap `Heap.empty`, operations `merge`,
`insert`, `delMin`, and `getMin`, invariant `pheap`, abstraction
`msetHeap`, and no emptiness-predicate argument. The specification
includes the definedness clause
`∀ q, pheap q → msetHeap q ≠ 0 → ∃ x, getMin q = some x`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms: A
Proof Assistant Approach*, ACM Books, 2025, Chapter 14,
Figures 14.1–14.2, for the specification apart from the definedness
clause; T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, for the operations and correctness facts.
The definedness clause is derived here.) -/
theorem priority_queue_merge_book [LinearOrder α] :
    PriorityQueueSpec (Heap.empty : Heap α) merge insert delMin getMin pheap
      msetHeap := by
  unfold PriorityQueueSpec
  refine ⟨msetHeap_empty, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [pheap]
  · intro x h hp
    rw [mset_insert x h]
    exact add_comm _ _
  · intro x h hp
    exact pheap_insert hp
  · intro h x hp _ hx
    exact mset_delMin hx
  · intro h hp _
    exact pheap_delMin hp
  · intro h x hp _ hx
    exact getMin_isLeast h x hx hp
  · intro h _ hne
    exact getMin_defined h hne
  · intro h1 h2 hp1 hp2
    exact mset_merge h1 h2
  · intro h1 h2 hp1 hp2
    exact pheap_merge hp1 hp2

end List1

end PairingHeap

end Cslib.Algorithms.Lean
