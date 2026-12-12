/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Pairing_Heap/Pairing_Heap_List2.thy` (Archive of Formal Proofs, entry `Pairing Heap`, https://isa-afp.org/entries/Pairing_Heap.html):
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
# Pairing heaps with nonempty nodes and child lists

`List2` represents a nonempty pairing heap by `Hp α`, whose sole constructor
stores a root value and a list of child nodes, and a possibly empty heap by
`Heap α := Option (Hp α)`. Thus `none` occurs only as the whole heap;
children are values of `Hp α`, not optional heaps. Neither type carries an
ordering or heap-invariant proof.

For a `LinearOrder α`, `link` compares two stored roots with strict `<`:
the first root remains the root only when it is strictly smaller, and
otherwise, including on equality, the second root remains the root. The
other node is prepended to the remaining root's child list. `merge` treats
`none` as an identity and links two `some` nodes; `insert` links a singleton
node as the first argument when the heap is `some`. `getMin` is
`Option`-valued: it returns `none` on `none` and the stored root on a `some`
node, which the definition alone does not assert to be least.
`delMin none = none`; on `some (.mk x hs)` it discards
`x` and returns `pass2 (pass1 hs)`, with no invariant premise in the
definition. `mergePairs` is the corresponding single recursive function on
child lists, and `mergePairs_eq` proves
`mergePairs hs = pass2 (pass1 hs)` for every `hs`.

The correctness results use the multiset abstraction `msetHeap` and the
invariant `invar`. They include the strengthened conjunction
`priority_queue_merge` and instantiations of the shared
`PriorityQueueMergeSpec` and `PriorityQueueSpec`. The `T*` functions assign
natural-number costs under the convention stated with their definitions;
they are not measurements of Lean execution time. The potential-function
analysis for this representation is in `PairingHeap.Amortized`.

References: T. Nipkow, `Pairing_Heap_List2.thy`, in the Archive of Formal
Proofs entry *Pairing Heap*
(https://isa-afp.org/entries/Pairing_Heap.html), for the representation,
operations, and correctness properties; and T. Nipkow (ed.), *Functional
Data Structures and Algorithms*, ACM Books, 2025, §23.1, Exercise 23.1,
and Appendix B.11. The definedness clauses for the `Option`-valued `getMin`
in the shared specifications are derived here and are not source clauses,
and `TmergePairs` uses the cost convention defined in this file.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean
namespace PairingHeap
namespace List2

variable {α : Type u}

/-- A nonempty pairing-heap node over `α : Type u`.

The sole constructor is `Hp.mk : α → List (Hp α) → Hp α`. In
`Hp.mk x hs`, `x` is the stored root value and `hs` is the list of child
nodes. The type imposes no ordering, nonemptiness condition on `hs`, or
heap invariant. -/
inductive Hp (α : Type u) where
  | mk : α → List (Hp α) → Hp α

/-- A possibly empty pairing heap, abbreviated by
`Heap α := Option (Hp α)`: `none` is the empty heap and `some h` is the
nonempty node `h`. Children inside `h` are still values of `Hp α`. -/
abbrev Heap (α : Type u) := Option (Hp α)

/-- The empty heap, defined by `empty = (none : Heap α)`. No ordering on
`α` is required. -/
def empty : Heap α := none

/-- The child list of a node, defined for every `x : α` and
`hs : List (Hp α)` by `hps (.mk x hs) = hs`. -/
def hps : Hp α → List (Hp α)
  | .mk _ hs => hs

@[simp] theorem hps_mk (x : α) (hs : List (Hp α)) :
    hps (.mk x hs) = hs := rfl

/-- The stored root value of a node, defined for every `x : α` and
`hs : List (Hp α)` by `root (.mk x hs) = x`. This definition makes no
minimality assertion. -/
def root : Hp α → α
  | .mk x _ => x

@[simp] theorem root_mk (x : α) (hs : List (Hp α)) :
    root (.mk x hs) = x := rfl

/-! ### Node counts and induction principles -/

/- Node counts, defined mutually by `sizeHp (.mk x hs) = 1 + sizeHpList hs`,
`sizeHpList [] = 0`, and
`sizeHpList (h :: hs) = sizeHp h + sizeHpList hs`. Only `Hp` nodes are
counted; list constructors and stored values contribute no additional count,
and no ordering on `α` is required. -/
mutual
def sizeHp : Hp α → ℕ
  | .mk _ hs => 1 + sizeHpList hs
def sizeHpList : List (Hp α) → ℕ
  | [] => 0
  | h :: hs => sizeHp h + sizeHpList hs
end

theorem sizeHp_eq (x : α) (hs : List (Hp α)) :
    sizeHp (.mk x hs) = 1 + sizeHpList hs := rfl

theorem sizeHpList_nil : sizeHpList ([] : List (Hp α)) = 0 := rfl

theorem sizeHpList_cons (h : Hp α) (hs : List (Hp α)) :
    sizeHpList (h :: hs) = sizeHp h + sizeHpList hs := rfl

theorem sizeHp_pos (h : Hp α) : 0 < sizeHp h := by
  obtain ⟨x, hs⟩ := h
  rw [sizeHp_eq]; omega

theorem sizeHpList_le_of_mem {hs : List (Hp α)} {h : Hp α}
    (hmem : h ∈ hs) : sizeHp h ≤ sizeHpList hs := by
  induction hs with
  | nil => simp at hmem
  | cons h' hs ih =>
    simp only [List.mem_cons] at hmem
    rw [sizeHpList_cons]
    rcases hmem with rfl | hmem
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih hmem) (Nat.le_add_left _ _)

theorem sizeHp_lt_of_mem (x : α) {hs : List (Hp α)} {h : Hp α}
    (hmem : h ∈ hs) : sizeHp h < sizeHp (.mk x hs) := by
  rw [sizeHp_eq]
  have := sizeHpList_le_of_mem hmem
  omega

/-- Induction principle for `Hp α`: for `P : Hp α → Prop`, if
`step : ∀ (x : α) (hs : List (Hp α)), (∀ h ∈ hs, P h) → P (.mk x hs)`,
then `P h` for the given `h : Hp α`. The induction hypotheses are exactly
for the members of the child list; there is no ordering or invariant
premise. -/
theorem Hp_ind {P : Hp α → Prop}
    (step : ∀ (x : α) (hs : List (Hp α)), (∀ h ∈ hs, P h) → P (.mk x hs))
    (h : Hp α) : P h := by
  have key : ∀ n : ℕ, ∀ h : Hp α, sizeHp h ≤ n → P h := by
    intro n
    induction n with
    | zero =>
      intro h hh
      obtain ⟨x, hs⟩ := h
      rw [sizeHp_eq] at hh
      omega
    | succ n ih =>
      intro h hh
      obtain ⟨x, hs⟩ := h
      apply step
      intro h' hh'
      apply ih
      have hlt := sizeHp_lt_of_mem x hh'
      omega
  exact key (sizeHp h) h le_rfl

/-- Strong induction on lists of nodes by `sizeHpList`: for
`P : List (Hp α) → Prop`, if `step` proves `P hs` for every `hs` from
`∀ hs' : List (Hp α), sizeHpList hs' < sizeHpList hs → P hs'`, then `P hs`
for the given `hs : List (Hp α)`. There is no ordering, invariant, or
relationship premise between `hs'` and `hs` beyond the strict node-count
inequality. -/
theorem List_size_ind {P : List (Hp α) → Prop}
    (step : ∀ hs : List (Hp α),
      (∀ hs' : List (Hp α), sizeHpList hs' < sizeHpList hs → P hs') → P hs)
    (hs : List (Hp α)) : P hs := by
  have key : ∀ n : ℕ, ∀ hs : List (Hp α), sizeHpList hs ≤ n → P hs := by
    intro n
    induction n with
    | zero =>
      intro hs hh
      apply step
      intro hs' hlt
      have : sizeHpList hs = 0 := by omega
      rw [this] at hlt; omega
    | succ n ih =>
      intro hs hh
      apply step
      intro hs' hlt
      apply ih
      omega
  exact key (sizeHpList hs) hs le_rfl

/-! ### Multiset abstraction -/

/- Multiset abstractions, defined mutually by
`msetHp (.mk x hs) = x ::ₘ msetHpList hs`, `msetHpList [] = 0`, and
`msetHpList (h :: hs) = msetHp h + msetHpList hs`. Stored values retain
their multiplicities, and no ordering on `α` is required. -/
mutual
def msetHp : Hp α → Multiset α
  | .mk x hs => x ::ₘ msetHpList hs
def msetHpList : List (Hp α) → Multiset α
  | [] => 0
  | h :: hs => msetHp h + msetHpList hs
end

theorem msetHp_eq (x : α) (hs : List (Hp α)) :
    msetHp (.mk x hs) = x ::ₘ msetHpList hs := rfl

theorem msetHpList_nil : msetHpList ([] : List (Hp α)) = 0 := rfl

theorem msetHpList_cons (h : Hp α) (hs : List (Hp α)) :
    msetHpList (h :: hs) = msetHp h + msetHpList hs := rfl

/-- The multiset abstraction of a possibly empty heap, defined by
`msetHeap none = 0` and `msetHeap (some h) = msetHp h`. Multiplicities are
retained, and no ordering on `α` is required. -/
def msetHeap : Heap α → Multiset α
  | none => 0
  | some h => msetHp h

@[simp] theorem msetHeap_none : msetHeap (none : Heap α) = 0 := rfl

@[simp] theorem msetHeap_some (h : Hp α) :
    msetHeap (some h) = msetHp h := rfl

theorem msetHp_ne_zero (h : Hp α) : msetHp h ≠ 0 := by
  induction h using Hp_ind with
  | step x hs _ =>
    rw [msetHp_eq]
    exact Multiset.cons_ne_zero

theorem msetHpList_mem {hs : List (Hp α)} {y : α} :
    y ∈ msetHpList hs ↔ ∃ h ∈ hs, y ∈ msetHp h := by
  induction hs with
  | nil => simp [msetHpList_nil]
  | cons h hs ih =>
    rw [msetHpList_cons, Multiset.mem_add, ih]
    constructor
    · rintro (hy | ⟨h', hh', hy⟩)
      · exact ⟨h, List.mem_cons_self, hy⟩
      · exact ⟨h', List.mem_cons_of_mem _ hh', hy⟩
    · rintro ⟨h', hh', hy⟩
      simp only [List.mem_cons] at hh'
      rcases hh' with rfl | hh'
      · exact Or.inl hy
      · exact Or.inr ⟨h', hh', hy⟩

theorem msetHp_mem {x y : α} {hs : List (Hp α)} :
    y ∈ msetHp (.mk x hs) ↔ y = x ∨ ∃ h ∈ hs, y ∈ msetHp h := by
  rw [msetHp_eq, Multiset.mem_cons, msetHpList_mem]

/-! ### Heap invariant -/

/- The heap property, for `[LinearOrder α]`, defined mutually by
`php (.mk x hs) = (∀ h ∈ hs, ∀ y ∈ msetHp h, x ≤ y) ∧ phpList hs`,
`phpList [] = True`, and `phpList (h :: hs) = php h ∧ phpList hs`.
The first conjunct for a node compares its stored root with every element
of each immediate child's whole subtree, and `phpList` imposes the property
recursively on the child list. -/
mutual
def php [LinearOrder α] : Hp α → Prop
  | .mk x hs => (∀ h ∈ hs, ∀ y ∈ msetHp h, x ≤ y) ∧ phpList hs
def phpList [LinearOrder α] : List (Hp α) → Prop
  | [] => True
  | h :: hs => php h ∧ phpList hs
end

theorem php_eq [LinearOrder α] (x : α) (hs : List (Hp α)) :
    php (.mk x hs) ↔
      (∀ h ∈ hs, ∀ y ∈ msetHp h, x ≤ y) ∧ phpList hs := Iff.rfl

theorem phpList_nil [LinearOrder α] :
    phpList ([] : List (Hp α)) ↔ True := Iff.rfl

theorem phpList_cons [LinearOrder α] (h : Hp α) (hs : List (Hp α)) :
    phpList (h :: hs) ↔ php h ∧ phpList hs := Iff.rfl

theorem phpList_of_mem [LinearOrder α] {hs : List (Hp α)} {h : Hp α}
    (hmem : h ∈ hs) (hphp : phpList hs) : php h := by
  induction hs with
  | nil => simp at hmem
  | cons h' hs ih =>
    simp only [List.mem_cons] at hmem
    rw [phpList_cons] at hphp
    rcases hmem with rfl | hmem
    · exact hphp.1
    · exact ih hmem hphp.2

theorem phpList_cons_of [LinearOrder α] {h : Hp α} {hs : List (Hp α)}
    (hh : php h) (hhs : phpList hs) : phpList (h :: hs) := ⟨hh, hhs⟩

/-- The heap invariant for a possibly empty heap, for `[LinearOrder α]`,
defined by `invar none = True` and `invar (some h) = php h`. -/
def invar [LinearOrder α] : Heap α → Prop
  | none => True
  | some h => php h

@[simp] theorem invar_none [LinearOrder α] :
    invar (none : Heap α) ↔ True := Iff.rfl

@[simp] theorem invar_some [LinearOrder α] (h : Hp α) :
    invar (some h) ↔ php h := Iff.rfl

/-- The emptiness predicate `isEmpty = fun ho => ho = none`. It returns a
`Prop`, not a `Bool`, and requires neither an ordering on `α` nor an
invariant premise. -/
def isEmpty : Heap α → Prop := fun ho => ho = none

/-! ### Operations -/

/-- The `Option`-valued stored-root operation, defined by
`getMin none = none` and `getMin (some (.mk x hs)) = some x` for every
`x` and `hs`. It requires no ordering or invariant premise, and the
definition alone does not assert that `x` is least. -/
def getMin : Heap α → Option α
  | none => none
  | some (.mk x _) => some x

@[simp] theorem getMin_none : getMin (none : Heap α) = none := rfl

@[simp] theorem getMin_some (x : α) (hs : List (Hp α)) :
    getMin (some (.mk x hs)) = some x := rfl

/-- Link two nonempty nodes, for `[LinearOrder α]`, by

`link (.mk x1 hs1) (.mk x2 hs2) =`
`if x1 < x2 then .mk x1 (.mk x2 hs2 :: hs1)`
`else .mk x2 (.mk x1 hs1 :: hs2)`.

Thus the second branch is taken whenever `¬ x1 < x2`, including
`x1 = x2`: the second stored root remains the root and the first node is
prepended to its child list. There is no invariant premise. -/
def link [LinearOrder α] : Hp α → Hp α → Hp α
  | .mk x1 hs1, .mk x2 hs2 =>
    if x1 < x2 then .mk x1 (.mk x2 hs2 :: hs1) else .mk x2 (.mk x1 hs1 :: hs2)

theorem link_eq_pos [LinearOrder α] {x1 x2 : α} {hs1 hs2 : List (Hp α)}
    (h : x1 < x2) :
    link (.mk x1 hs1) (.mk x2 hs2) = .mk x1 (.mk x2 hs2 :: hs1) := by
  simp [link, h]

theorem link_eq_neg [LinearOrder α] {x1 x2 : α} {hs1 hs2 : List (Hp α)}
    (h : ¬ x1 < x2) :
    link (.mk x1 hs1) (.mk x2 hs2) = .mk x2 (.mk x1 hs1 :: hs2) := by
  simp [link, h]

/-- Merge two possibly empty heaps, for `[LinearOrder α]`, by the cases
`merge none ho = ho`, `merge (some h) none = some h`, and
`merge (some h1) (some h2) = some (link h1 h2)`. There is no invariant
premise; the tie convention in the last case is `link`'s. -/
def merge [LinearOrder α] : Heap α → Heap α → Heap α
  | none, ho => ho
  | some h, none => some h
  | some h1, some h2 => some (link h1 h2)

@[simp] theorem merge_none_left [LinearOrder α] (ho : Heap α) :
    merge (none : Heap α) ho = ho := by
  cases ho <;> rfl

@[simp] theorem merge_none_right [LinearOrder α] (ho : Heap α) :
    merge ho (none : Heap α) = ho := by
  cases ho <;> rfl

theorem merge_some_some [LinearOrder α] (h1 h2 : Hp α) :
    merge (some h1) (some h2) = some (link h1 h2) := rfl

/-- Insert a value, for `[LinearOrder α]`, by
`insert x none = some (.mk x [])` and
`insert x (some h) = some (link (.mk x []) h)`. The singleton node is
`link`'s first argument, and there is no invariant premise. -/
def insert [LinearOrder α] (x : α) : Heap α → Heap α
  | none => some (.mk x [])
  | some h => some (link (.mk x []) h)

/-- Link nonoverlapping adjacent pairs from the front of a child list, for
`[LinearOrder α]`: `pass1 (h1 :: h2 :: hs) = link h1 h2 :: pass1 hs`, while
the catch-all case returns a list of length less than two unchanged, so
`pass1 [] = []` and `pass1 [h] = [h]`. There is no invariant premise. -/
def pass1 [LinearOrder α] : List (Hp α) → List (Hp α)
  | h1 :: h2 :: hs => link h1 h2 :: pass1 hs
  | hs => hs

theorem pass1_nil [LinearOrder α] : pass1 ([] : List (Hp α)) = [] := rfl

theorem pass1_single [LinearOrder α] (h : Hp α) : pass1 [h] = [h] := rfl

theorem pass1_cons2 [LinearOrder α] (h1 h2 : Hp α) (hs : List (Hp α)) :
    pass1 (h1 :: h2 :: hs) = link h1 h2 :: pass1 hs := rfl

/-- Combine a child list by recursion on its tail, for `[LinearOrder α]`:
`pass2 [] = none`, and `pass2 (h :: hs)` is
`some (match pass2 hs with | none => h | some h' => link h h')`.
Thus a cons case always returns `some`, with `h` as `link`'s first argument
when the tail returns a node. There is no invariant premise. -/
def pass2 [LinearOrder α] : List (Hp α) → Heap α
  | [] => none
  | h :: hs =>
    some (match pass2 hs with | none => h | some h' => link h h')

theorem pass2_nil [LinearOrder α] : pass2 ([] : List (Hp α)) = none := rfl

theorem pass2_cons [LinearOrder α] (h : Hp α) (hs : List (Hp α)) :
    pass2 (h :: hs) =
      some (match pass2 hs with | none => h | some h' => link h h') := rfl

theorem pass2_eq_none_iff [LinearOrder α] {hs : List (Hp α)} :
    pass2 hs = none ↔ hs = [] := by
  cases hs with
  | nil => simp [pass2_nil]
  | cons h hs => simp [pass2_cons]

theorem pass2_ne_none_of_ne_nil [LinearOrder α] {hs : List (Hp α)}
    (hne : hs ≠ []) : pass2 hs ≠ none := by
  intro hcontra
  rw [pass2_eq_none_iff] at hcontra
  exact hne hcontra

/-- Existence of a node returned by `pass2` on a nonempty list: for
`[LinearOrder α]` and `hs : List (Hp α)`, if `hs ≠ []`, then
`∃ h : Hp α, pass2 hs = some h`. This is an existence statement only; it
gives no further characterization of `h` and has no invariant premise. -/
theorem pass2_some_exists [LinearOrder α] {hs : List (Hp α)} (hne : hs ≠ []) :
    ∃ h : Hp α, pass2 hs = some h := by
  cases hpass : pass2 hs with
  | none => exact absurd hpass (pass2_ne_none_of_ne_nil hne)
  | some h => exact ⟨h, rfl⟩

/-- Delete the stored root and combine its children in two passes, for
`[LinearOrder α]`: `delMin none = none` and
`delMin (some (.mk x hs)) = pass2 (pass1 hs)` for every `x` and `hs`.
The definition has no invariant premise and does not itself assert that
the discarded `x` is least. -/
def delMin [LinearOrder α] : Heap α → Heap α
  | none => none
  | some (.mk _ hs) => pass2 (pass1 hs)

@[simp] theorem delMin_none [LinearOrder α] :
    delMin (none : Heap α) = none := rfl

theorem delMin_some [LinearOrder α] (x : α) (hs : List (Hp α)) :
    delMin (some (.mk x hs)) = pass2 (pass1 hs) := rfl

/-- Combine a child list by one recursion in steps of two, for
`[LinearOrder α]`: `mergePairs [] = none`, `mergePairs [h] = some h`, and
`mergePairs (h1 :: h2 :: hs)` is `some` of the following value. Let
`h12 := link h1 h2`; the value is `h12` if `mergePairs hs = none`, and
`link h12 h` if `mergePairs hs = some h`. There is no invariant premise.

Reference: T. Nipkow (ed.), *Functional Data Structures and Algorithms*,
ACM Books, 2025, Exercise 23.1. -/
def mergePairs [LinearOrder α] : List (Hp α) → Heap α
  | [] => none
  | [h] => some h
  | h1 :: h2 :: hs =>
    some (let h12 := link h1 h2
      match mergePairs hs with | none => h12 | some h => link h12 h)

theorem mergePairs_nil [LinearOrder α] :
    mergePairs ([] : List (Hp α)) = none := rfl

theorem mergePairs_single [LinearOrder α] (h : Hp α) :
    mergePairs [h] = some h := rfl

theorem mergePairs_cons2 [LinearOrder α] (h1 h2 : Hp α) (hs : List (Hp α)) :
    mergePairs (h1 :: h2 :: hs) =
      some (let h12 := link h1 h2
        match mergePairs hs with | none => h12 | some h => link h12 h) := rfl

/-! ### Assigned cost functions

The `T*` functions define natural-number charges. They are not measurements
of Lean execution time and make no claim about total runtime; in particular,
a charge of `0` means only that an operation is uncharged in this convention.
The definitions are:

* `Tlink h1 h2 = 0`, `Tinsert x ho = 0`, and `Tmerge ho1 ho2 = 0` for all
  arguments;
* `Tpass1 [] = 1`, `Tpass1 [h] = 1`, and
  `Tpass1 (h1 :: h2 :: hs) = 1 + Tpass1 hs`;
* `Tpass2 [] = 1` and `Tpass2 (h :: hs) = 1 + Tpass2 hs`;
* `TdelMin none = 0` and
  `TdelMin (some (.mk x hs)) = Tpass1 hs + Tpass2 (pass1 hs)`;
* `TmergePairs [] = 1`, `TmergePairs [h] = 1`, and
  `TmergePairs (h1 :: h2 :: hs) = 1 + TmergePairs hs`.

Only `TdelMin` requires `[LinearOrder α]`, because its nonempty case mentions
`pass1 hs`; the other functions require no ordering. Links inside the passes
add no separate `Tlink` term, and the nonempty `TdelMin` case adds no charge
beyond its two pass terms.

Reference: T. Nipkow (ed.), *Functional Data Structures and Algorithms*,
ACM Books, 2025, Appendix B.11, for the charges for `link`, `merge`, the two
passes, and `delMin`. `Tinsert` is also identically `0` here. `TmergePairs`
is not an equation of that reference; it is defined here with the same
list-shape recursion as `Tpass1`.
-/

/-- The assigned cost of `link`: `Tlink h1 h2 = 0` for every
`h1 h2 : Hp α`. This definition requires no ordering on `α` and does not
assert that evaluating `link` takes no time. -/
def Tlink : Hp α → Hp α → ℕ
  | _, _ => 0

def Tinsert : α → Heap α → ℕ
  | _, _ => 0

def Tmerge : Heap α → Heap α → ℕ
  | _, _ => 0

def Tpass1 : List (Hp α) → ℕ
  | [] => 1
  | _ :: [] => 1
  | _ :: _ :: hs => 1 + Tpass1 hs

def Tpass2 : List (Hp α) → ℕ
  | [] => 1
  | _ :: hs => 1 + Tpass2 hs

def TdelMin [LinearOrder α] : Heap α → ℕ
  | none => 0
  | some (.mk _ hs) => Tpass1 hs + Tpass2 (pass1 hs)

def TmergePairs : List (Hp α) → ℕ
  | [] => 1
  | _ :: [] => 1
  | _ :: _ :: hs => 1 + TmergePairs hs

theorem Tpass2_eq_length (hs : List (Hp α)) : Tpass2 hs = hs.length + 1 := by
  induction hs with
  | nil => rfl
  | cons _ hs ih =>
    change 1 + Tpass2 hs = hs.length + 1 + 1
    rw [ih]
    omega

theorem Tpass1_cons2 (h1 h2 : Hp α) (hs : List (Hp α)) :
    Tpass1 (h1 :: h2 :: hs) = 1 + Tpass1 hs := rfl

theorem TmergePairs_cons2 (h1 h2 : Hp α) (hs : List (Hp α)) :
    TmergePairs (h1 :: h2 :: hs) = 1 + TmergePairs hs := rfl

/-- The exact assigned-cost identity
`Tpass2 (pass1 hs) + Tpass1 hs = hs.length + 2`, for `[LinearOrder α]` and
every `hs : List (Hp α)`. There is no invariant or nonemptiness premise, and
the statement is about the `T*` charges, not total runtime. -/
theorem Tpass2_pass1_add_Tpass1 [LinearOrder α] (hs : List (Hp α)) :
    Tpass2 (pass1 hs) + Tpass1 hs = hs.length + 2 := by
  induction hs using List.twoStepInduction with
  | nil => rfl
  | singleton h =>
    change Tpass2 (pass1 [h]) + Tpass1 [h] = 1 + 2
    rw [pass1_single]
    rw [Tpass2_eq_length]
    rfl
  | cons_cons h1 h2 hs ih _ =>
    rw [pass1_cons2, show Tpass2 (link h1 h2 :: pass1 hs) = 1 + Tpass2 (pass1 hs) from rfl,
      Tpass1_cons2]
    have hlen : (h1 :: h2 :: hs).length = hs.length + 2 := rfl
    omega

theorem Tpass1_eq_length_div_two (hs : List (Hp α)) :
    Tpass1 hs = hs.length / 2 + 1 := by
  induction hs using List.twoStepInduction with
  | nil => simp [Tpass1]
  | singleton h => simp [Tpass1]
  | cons_cons h1 h2 hs ih _ =>
    rw [Tpass1_cons2, ih]
    show 1 + (hs.length / 2 + 1) = (h1 :: h2 :: hs).length / 2 + 1
    have hlen : (h1 :: h2 :: hs).length = hs.length + 2 := rfl
    omega

theorem TmergePairs_eq_length_div_two (hs : List (Hp α)) :
    TmergePairs hs = hs.length / 2 + 1 := by
  induction hs using List.twoStepInduction with
  | nil => simp [TmergePairs]
  | singleton h => simp [TmergePairs]
  | cons_cons h1 h2 hs ih _ =>
    rw [TmergePairs_cons2, ih]
    show 1 + (hs.length / 2 + 1) = (h1 :: h2 :: hs).length / 2 + 1
    have hlen : (h1 :: h2 :: hs).length = hs.length + 2 := rfl
    omega

/-! ### Correctness: multiset lemmas -/

theorem msetHp_link [LinearOrder α] (h1 h2 : Hp α) :
    msetHp (link h1 h2) = msetHp h1 + msetHp h2 := by
  obtain ⟨x1, hs1⟩ := h1
  obtain ⟨x2, hs2⟩ := h2
  by_cases hc : x1 < x2
  · rw [link_eq_pos hc, msetHp_eq, msetHpList_cons, msetHp_eq, msetHp_eq]
    simp only [← Multiset.singleton_add]
    ac_rfl
  · rw [link_eq_neg hc, msetHp_eq, msetHpList_cons, msetHp_eq, msetHp_eq]
    simp only [← Multiset.singleton_add]
    ac_rfl

theorem msetHpList_singleton (h : Hp α) : msetHpList [h] = msetHp h := by
  rw [msetHpList_cons, msetHpList_nil, add_zero]

theorem mset_merge [LinearOrder α] (ho1 ho2 : Heap α) :
    msetHeap (merge ho1 ho2) = msetHeap ho1 + msetHeap ho2 := by
  cases ho1 with
  | none => simp [merge_none_left]
  | some h1 =>
    cases ho2 with
    | none => rw [merge_none_right]; simp
    | some h2 => simp [merge_some_some, msetHp_link]

theorem mset_insert [LinearOrder α] (x : α) (ho : Heap α) :
    msetHeap (insert x ho) = {x} + msetHeap ho := by
  cases ho with
  | none =>
    change msetHeap (some (.mk x [])) = {x} + msetHeap none
    rw [msetHeap_some, msetHeap_none, msetHp_eq, msetHpList_nil, ← Multiset.singleton_add, add_zero]
  | some h =>
    change msetHeap (some (link (.mk x []) h)) = {x} + msetHeap h
    rw [msetHeap_some, msetHp_link, msetHp_eq, msetHpList_nil, ← Multiset.singleton_add, add_zero]
    rw [msetHeap_some]

theorem msetHpList_pass1 [LinearOrder α] (hs : List (Hp α)) :
    msetHpList (pass1 hs) = msetHpList hs := by
  induction hs using List.twoStepInduction with
  | nil => rfl
  | singleton h => rfl
  | cons_cons h1 h2 hs ih _ =>
    rw [pass1_cons2, msetHpList_cons, msetHp_link, ih]
    rw [msetHpList_cons, msetHpList_cons]
    ac_rfl

theorem mset_pass2 [LinearOrder α] (hs : List (Hp α)) :
    msetHeap (pass2 hs) = msetHpList hs := by
  induction hs with
  | nil => simp [pass2_nil, msetHpList_nil, msetHeap_none]
  | cons h hs ih =>
    rw [pass2_cons]
    cases hpass : pass2 hs with
    | none =>
      have hhs : hs = [] := by
        rw [← pass2_eq_none_iff]; exact hpass
      subst hhs
      simp [msetHpList_singleton]
    | some h' =>
      have hih : msetHp h' = msetHpList hs := by
        have := ih
        rw [hpass] at this
        simpa using this
      simp only [msetHeap_some, msetHp_link, hih, msetHpList_cons]

theorem mset_delMin [LinearOrder α] (ho : Heap α) (x : α)
    (hx : getMin ho = some x) :
    msetHeap (delMin ho) = msetHeap ho - {x} := by
  cases ho with
  | none => simp [getMin_none] at hx
  | some h =>
    obtain ⟨r, hs⟩ := h
    simp only [getMin_some, Option.some.injEq] at hx
    subst hx
    rw [delMin_some, mset_pass2, msetHpList_pass1, msetHeap_some, msetHp_eq]
    rw [Multiset.sub_singleton, Multiset.erase_cons_head]

/-! ### Correctness: invariant lemmas -/

theorem php_link [LinearOrder α] {h1 h2 : Hp α} (h1p : php h1) (h2p : php h2) :
    php (link h1 h2) := by
  obtain ⟨x1, hs1⟩ := h1
  obtain ⟨x2, hs2⟩ := h2
  rw [php_eq] at h1p h2p
  by_cases hc : x1 < x2
  · rw [link_eq_pos hc, php_eq]
    constructor
    · intro h' hh'
      simp only [List.mem_cons] at hh'
      rcases hh' with rfl | hh'
      · intro y hy
        rw [msetHp_mem] at hy
        rcases hy with rfl | ⟨h'', hh'', hy⟩
        · exact le_of_lt hc
        · exact le_trans (le_of_lt hc) (h2p.1 h'' hh'' y hy)
      · intro y hy
        exact h1p.1 h' hh' y hy
    · exact ⟨h2p, h1p.2⟩
  · rw [link_eq_neg hc, php_eq]
    constructor
    · intro h' hh'
      simp only [List.mem_cons] at hh'
      rcases hh' with rfl | hh'
      · intro y hy
        rw [msetHp_mem] at hy
        rcases hy with rfl | ⟨h'', hh'', hy⟩
        · exact le_of_not_gt hc
        · exact le_trans (le_of_not_gt hc) (h1p.1 h'' hh'' y hy)
      · intro y hy
        exact h2p.1 h' hh' y hy
    · exact ⟨h1p, h2p.2⟩

theorem invar_merge [LinearOrder α] {ho1 ho2 : Heap α} (h1 : invar ho1)
    (h2 : invar ho2) : invar (merge ho1 ho2) := by
  cases ho1 with
  | none => rw [merge_none_left]; exact h2
  | some hp1 =>
    cases ho2 with
    | none => rw [merge_none_right]; exact h1
    | some hp2 =>
      rw [merge_some_some]
      exact php_link h1 h2

theorem invar_insert [LinearOrder α] {x : α} {ho : Heap α} (h : invar ho) :
    invar (insert x ho) := by
  cases ho with
  | none =>
    simp only [insert, invar_some]
    rw [php_eq]
    constructor
    · intro h' hh'
      simp at hh'
    · trivial
  | some hp =>
    simp only [insert, invar_some]
    have hphp : php (.mk x []) := by
      rw [php_eq]
      constructor
      · intro h' hh'
        simp at hh'
      · trivial
    exact php_link hphp h

theorem invar_pass1 [LinearOrder α] {hs : List (Hp α)}
    (hall : ∀ h ∈ hs, php h) : ∀ h ∈ pass1 hs, php h := by
  induction hs using List.twoStepInduction with
  | nil =>
    intro h hh'
    rw [pass1_nil] at hh'
    simp at hh'
  | singleton a =>
    intro h' hh'
    rw [pass1_single] at hh'
    simp only [List.mem_singleton] at hh'
    subst hh'
    exact hall _ List.mem_cons_self
  | cons_cons h1 h2 hs ih _ =>
    intro h' hh'
    rw [pass1_cons2] at hh'
    simp only [List.mem_cons] at hh'
    rcases hh' with rfl | hh'
    · exact php_link (hall h1 List.mem_cons_self)
        (hall h2 (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact ih (fun h hh => hall h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hh))) h' hh'

theorem invar_pass2 [LinearOrder α] {hs : List (Hp α)}
    (hall : ∀ h ∈ hs, php h) : invar (pass2 hs) := by
  induction hs with
  | nil => trivial
  | cons h hs ih =>
    rw [pass2_cons]
    cases hpass : pass2 hs with
    | none =>
      exact hall h (List.mem_cons_self)
    | some h' =>
      have ih' : php h' := by
        have := ih (fun h hh => hall h (List.mem_cons_of_mem _ hh))
        rw [hpass] at this
        exact this
      exact php_link (hall h (List.mem_cons_self)) ih'

theorem invar_delMin [LinearOrder α] {ho : Heap α} (h : invar ho) :
    invar (delMin ho) := by
  cases ho with
  | none => exact h
  | some hp =>
    obtain ⟨x, hs⟩ := hp
    rw [delMin_some]
    apply invar_pass2
    apply invar_pass1
    intro h' hh'
    have hphp : php (.mk x hs) := h
    rw [php_eq] at hphp
    exact phpList_of_mem hh' hphp.2

/-! ### Correctness: `getMin` lemmas -/

theorem getMin_mem (ho : Heap α) (x : α) (hx : getMin ho = some x) :
    x ∈ msetHeap ho := by
  cases ho with
  | none => simp [getMin_none] at hx
  | some h =>
    obtain ⟨r, hs⟩ := h
    simp only [getMin_some, Option.some.injEq] at hx
    subst hx
    simp [msetHeap_some, msetHp_eq]

theorem getMin_le [LinearOrder α] (ho : Heap α) (x y : α)
    (hx : getMin ho = some x) (hinv : invar ho) (hy : y ∈ msetHeap ho) :
    x ≤ y := by
  cases ho with
  | none => simp [getMin_none] at hx
  | some h =>
    obtain ⟨r, hs⟩ := h
    simp only [getMin_some, Option.some.injEq] at hx
    subst hx
    have hphp : php (.mk r hs) := hinv
    rw [php_eq] at hphp
    rw [msetHeap_some, msetHp_eq, Multiset.mem_cons] at hy
    rcases hy with rfl | hy
    · exact le_refl _
    · rw [msetHpList_mem] at hy
      obtain ⟨h', hh', hy⟩ := hy
      exact hphp.1 h' hh' y hy

theorem getMin_isLeast [LinearOrder α] (ho : Heap α) (x : α)
    (hx : getMin ho = some x) (hinv : invar ho) :
    IsLeast {y | y ∈ msetHeap ho} x := by
  refine ⟨getMin_mem ho x hx, ?_⟩
  intro y hy
  exact getMin_le ho x y hx hinv hy

/-- Definedness of `getMin` from a nonzero multiset abstraction: for every
`ho : Heap α`, if `msetHeap ho ≠ 0`, then `∃ x, getMin ho = some x`.
There is no ordering or invariant premise. -/
theorem getMin_defined (ho : Heap α) (hne : msetHeap ho ≠ 0) :
    ∃ x, getMin ho = some x := by
  cases ho with
  | none => simp [msetHeap] at hne
  | some h =>
    obtain ⟨x, hs⟩ := h
    exact ⟨x, rfl⟩

theorem msetHeap_eq_zero_iff (ho : Heap α) : msetHeap ho = 0 ↔ ho = none := by
  cases ho with
  | none => simp [msetHeap_none]
  | some h =>
    obtain ⟨x, hs⟩ := h
    constructor
    · intro hcontra
      have hc := congrArg Multiset.card hcontra
      simp only [msetHeap_some, msetHp_eq, Multiset.card_cons,
        Multiset.card_zero] at hc
      omega
    · intro hcontra
      simp at hcontra

/-! ### Priority-queue specifications -/

/-- The strengthened priority-queue conjunction for `List2`, for
`[LinearOrder α]`, carrier `Heap α`, operations `empty`, `insert`, `delMin`,
`getMin`, and `merge`, invariant `invar`, and multiset abstraction
`msetHeap`. It is the conjunction of the following 12 clauses, in this order:

1. `msetHeap (empty : Heap α) = 0`.
2. `∀ ho : Heap α, msetHeap ho = 0 ↔ ho = none`.
3. `∀ (x : α) (ho : Heap α), msetHeap (insert x ho) = {x} + msetHeap ho`.
4. `∀ (ho : Heap α) (x : α), getMin ho = some x →`
   `msetHeap (delMin ho) = msetHeap ho - {x}`.
5. `∀ (ho : Heap α) (x : α), getMin ho = some x → x ∈ msetHeap ho`.
6. `∀ (ho : Heap α) (x y : α), getMin ho = some x → invar ho →`
   `y ∈ msetHeap ho → x ≤ y`.
7. `∀ ho : Heap α, msetHeap ho ≠ 0 → ∃ x, getMin ho = some x`.
8. `invar (empty : Heap α)`.
9. `∀ (x : α) (ho : Heap α), invar ho → invar (insert x ho)`.
10. `∀ ho : Heap α, invar ho → invar (delMin ho)`.
11. `∀ ho1 ho2 : Heap α,`
    `msetHeap (merge ho1 ho2) = msetHeap ho1 + msetHeap ho2`.
12. `∀ ho1 ho2 : Heap α, invar ho1 → invar ho2 → invar (merge ho1 ho2)`.

The scope is exactly as listed: clauses 2, 3, and 11 are unconditional;
clauses 4 and 5 assume only `getMin ho = some x`; clause 7 assumes only
`msetHeap ho ≠ 0`, with no invariant premise; and clause 10 assumes only
`invar ho`, with no nonemptiness premise. Clause 2 mentions `none` directly
rather than `isEmpty`, and clause 3 has the singleton first.

Reference: `Pairing_Heap_List2.thy` in the Archive of Formal Proofs entry
*Pairing Heap*, for the underlying operations and correctness properties.
This exact 12-clause conjunction is the Lean statement: leastness is split
into clauses 5 and 6, several clauses omit invariant or nonemptiness
premises as listed, and clause 7 is derived here and is not a source
clause. -/
theorem priority_queue_merge [LinearOrder α] :
    (msetHeap (empty : Heap α) = 0) ∧
    (∀ ho : Heap α, msetHeap ho = 0 ↔ ho = none) ∧
    (∀ (x : α) (ho : Heap α),
      msetHeap (insert x ho) = {x} + msetHeap ho) ∧
    (∀ (ho : Heap α) (x : α), getMin ho = some x →
      msetHeap (delMin ho) = msetHeap ho - {x}) ∧
    (∀ (ho : Heap α) (x : α), getMin ho = some x → x ∈ msetHeap ho) ∧
    (∀ (ho : Heap α) (x y : α), getMin ho = some x → invar ho →
      y ∈ msetHeap ho → x ≤ y) ∧
    (∀ (ho : Heap α), msetHeap ho ≠ 0 → ∃ x, getMin ho = some x) ∧
    invar (empty : Heap α) ∧
    (∀ (x : α) (ho : Heap α), invar ho → invar (insert x ho)) ∧
    (∀ ho : Heap α, invar ho → invar (delMin ho)) ∧
    (∀ (ho1 ho2 : Heap α),
      msetHeap (merge ho1 ho2) = msetHeap ho1 + msetHeap ho2) ∧
    (∀ (ho1 ho2 : Heap α), invar ho1 → invar ho2 → invar (merge ho1 ho2)) := by
  refine ⟨rfl, ?_, mset_insert, mset_delMin, getMin_mem, getMin_le, ?_, trivial,
    fun _ _ h => invar_insert h, fun ho h => invar_delMin h, mset_merge,
    fun ho1 ho2 h1 h2 => invar_merge h1 h2⟩
  · intro ho
    cases ho with
    | none => simp
    | some h =>
      constructor
      · intro hcontra
        exact absurd hcontra (msetHp_ne_zero h)
      · intro hcontra
        exact absurd hcontra (by simp)
  · intro ho hne
    exact getMin_defined ho hne

/-- `List2` satisfies the locale-form specification
`PriorityQueueMergeSpec (empty : Heap α) isEmpty merge insert delMin getMin`
`invar msetHeap`, for `[LinearOrder α]`. Thus the carrier is `Heap α`, the
operations and predicate are `empty`, `isEmpty`, `merge`, `insert`, `delMin`,
and `getMin` in that parameter order, the invariant is `invar`, and the
multiset abstraction is `msetHeap`. The 11 conjuncts are, in order:

1. `msetHeap empty = 0`.
2. `∀ ho : Heap α, invar ho → (isEmpty ho ↔ msetHeap ho = 0)`.
3. `∀ (x : α) (ho : Heap α), invar ho →`
   `msetHeap (insert x ho) = msetHeap ho + {x}`.
4. `∀ (ho : Heap α) (x : α), invar ho → msetHeap ho ≠ 0 →`
   `getMin ho = some x → msetHeap (delMin ho) = msetHeap ho - {x}`.
5. `∀ (ho : Heap α) (x : α), invar ho → msetHeap ho ≠ 0 →`
   `getMin ho = some x → IsLeast {y | y ∈ msetHeap ho} x`.
6. `∀ ho : Heap α, invar ho → msetHeap ho ≠ 0 → ∃ x, getMin ho = some x`.
7. `invar empty`.
8. `∀ (x : α) (ho : Heap α), invar ho → invar (insert x ho)`.
9. `∀ ho : Heap α, invar ho → msetHeap ho ≠ 0 → invar (delMin ho)`.
10. `∀ ho1 ho2 : Heap α, invar ho1 → invar ho2 →`
    `msetHeap (merge ho1 ho2) = msetHeap ho1 + msetHeap ho2`.
11. `∀ ho1 ho2 : Heap α, invar ho1 → invar ho2 → invar (merge ho1 ho2)`.

References: `Pairing_Heap_List2.thy` in the Archive of Formal Proofs entry
*Pairing Heap* for the underlying implementation and correctness, and the
`Priority_Queue_Merge` locale in the Isabelle distribution's
`HOL-Data_Structures/Priority_Queue_Specs.thy` for the form of clauses 1–5
and 7–11. Clause 6 is derived here and is not a clause of that locale. -/
theorem priority_queue_merge_locale [LinearOrder α] :
    PriorityQueueMergeSpec (empty : Heap α) isEmpty merge insert delMin getMin
      invar msetHeap := by
  unfold PriorityQueueMergeSpec
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, trivial, ?_, ?_, ?_, ?_⟩
  · intro ho _
    exact (msetHeap_eq_zero_iff ho).symm
  · intro x ho _
    rw [mset_insert]
    exact add_comm _ _
  · intro ho x _ _ hx
    exact mset_delMin ho x hx
  · intro ho x hinv _ hx
    exact getMin_isLeast ho x hx hinv
  · intro ho _ hne
    exact getMin_defined ho hne
  · intro x ho h
    exact invar_insert h
  · intro ho h _
    exact invar_delMin h
  · intro ho1 ho2 h1 h2
    exact mset_merge ho1 ho2
  · intro ho1 ho2 h1 h2
    exact invar_merge h1 h2

/-- `List2` satisfies the nine-property specification with definedness,
`PriorityQueueSpec (empty : Heap α) merge insert delMin getMin invar`
`msetHeap`, for `[LinearOrder α]`. Thus the carrier is `Heap α`, the
operations are `empty`, `merge`, `insert`, `delMin`, and `getMin` in that
parameter order, the invariant is `invar`, and the multiset abstraction is
`msetHeap`. There is no `isEmpty` parameter or clause. The 10 conjuncts are,
in order:

1. `msetHeap empty = 0`.
2. `invar empty`.
3. `∀ (x : α) (ho : Heap α), invar ho →`
   `msetHeap (insert x ho) = msetHeap ho + {x}`.
4. `∀ (x : α) (ho : Heap α), invar ho → invar (insert x ho)`.
5. `∀ (ho : Heap α) (x : α), invar ho → msetHeap ho ≠ 0 →`
   `getMin ho = some x → msetHeap (delMin ho) = msetHeap ho - {x}`.
6. `∀ ho : Heap α, invar ho → msetHeap ho ≠ 0 → invar (delMin ho)`.
7. `∀ (ho : Heap α) (x : α), invar ho → msetHeap ho ≠ 0 →`
   `getMin ho = some x → IsLeast {y | y ∈ msetHeap ho} x`.
8. `∀ ho : Heap α, invar ho → msetHeap ho ≠ 0 → ∃ x, getMin ho = some x`.
9. `∀ ho1 ho2 : Heap α, invar ho1 → invar ho2 →`
   `msetHeap (merge ho1 ho2) = msetHeap ho1 + msetHeap ho2`.
10. `∀ ho1 ho2 : Heap α, invar ho1 → invar ho2 → invar (merge ho1 ho2)`.

References: `Pairing_Heap_List2.thy` in the Archive of Formal Proofs entry
*Pairing Heap* for the underlying implementation and correctness, and
T. Nipkow (ed.), *Functional Data Structures and Algorithms*, ACM Books,
2025, Figures 14.1–14.2, for the form and order of clauses 1–7, 9, and 10.
Clause 8 is derived here, before the merge clauses, and is not one of the
nine properties. -/
theorem priority_queue_merge_book [LinearOrder α] :
    PriorityQueueSpec (empty : Heap α) merge insert delMin getMin invar
      msetHeap := by
  unfold PriorityQueueSpec
  refine ⟨rfl, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x ho _
    rw [mset_insert]
    exact add_comm _ _
  · intro x ho h
    exact invar_insert h
  · intro ho x _ _ hx
    exact mset_delMin ho x hx
  · intro ho h _
    exact invar_delMin h
  · intro ho x hinv _ hx
    exact getMin_isLeast ho x hx hinv
  · intro ho _ hne
    exact getMin_defined ho hne
  · intro ho1 ho2 h1 h2
    exact mset_merge ho1 ho2
  · intro ho1 ho2 h1 h2
    exact invar_merge h1 h2

/-! ### `mergePairs` and its assigned cost -/

/-- For `[LinearOrder α]` and every `hs : List (Hp α)`,
`mergePairs hs = pass2 (pass1 hs)`. There is no invariant or nonemptiness
premise.

Reference: T. Nipkow (ed.), *Functional Data Structures and Algorithms*,
ACM Books, 2025, Exercise 23.1, part 1. -/
theorem mergePairs_eq [LinearOrder α] (hs : List (Hp α)) :
    mergePairs hs = pass2 (pass1 hs) := by
  induction hs using List.twoStepInduction with
  | nil => rfl
  | singleton h =>
    show mergePairs [h] = pass2 (pass1 [h])
    rw [mergePairs_single, pass1_single]
    rfl
  | cons_cons h1 h2 hs ih _ =>
    rw [mergePairs_cons2, pass1_cons2, pass2_cons]
    cases hpass : pass2 (pass1 hs) with
    | none =>
      have hmp : mergePairs hs = none := by rw [ih, hpass]
      rw [hmp]
    | some h' =>
      have hmp : mergePairs hs = some h' := by rw [ih, hpass]
      rw [hmp]

/-- For `[LinearOrder α]` and every `hs : List (Hp α)`, the assigned costs
satisfy `TmergePairs hs ≤ Tpass1 hs + Tpass2 (pass1 hs)`. There is no
invariant or nonemptiness premise, and the statement is not a claim about
total runtime.

Reference: T. Nipkow (ed.), *Functional Data Structures and Algorithms*,
ACM Books, 2025, Exercise 23.1, part 2; `TmergePairs` itself uses the cost
convention defined in this file. -/
theorem mergePairs_time_le [LinearOrder α] (hs : List (Hp α)) :
    TmergePairs hs ≤ Tpass1 hs + Tpass2 (pass1 hs) := by
  rw [TmergePairs_eq_length_div_two, Tpass1_eq_length_div_two]
  have hnonneg : 0 ≤ Tpass2 (pass1 hs) := Nat.zero_le _
  omega

end List2

end PairingHeap

end Cslib.Algorithms.Lean
