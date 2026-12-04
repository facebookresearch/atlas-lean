/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`src/HOL/Data_Structures/Array_Braun.thy` (Isabelle distribution):
Copyright (c) 1986-2026, University of Cambridge, Technische
Universitaet Muenchen, and contributors. All rights reserved.
Licensed under the BSD license of the Isabelle distribution.
Authors: Tobias Nipkow, with contributions by Thomas Sewell

`src/HOL/Data_Structures/Braun_Tree.thy` (Isabelle distribution):
Copyright (c) 1986-2026, University of Cambridge, Technische
Universitaet Muenchen, and contributors. All rights reserved.
Licensed under the BSD license of the Isabelle distribution.
Authors: Tobias Nipkow

`src/HOL/Data_Structures/Array_Specs.thy` (Isabelle distribution):
Copyright (c) 1986-2026, University of Cambridge, Technische
Universitaet Muenchen, and contributors. All rights reserved.
Licensed under the BSD license of the Isabelle distribution.
Authors: Tobias Nipkow
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Basic
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Splice
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Array
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Init
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
public import Mathlib.Order.MinMax

/-!
# Flexible arrays

The flexible-array operations on Braun trees: `del_hi`, `add_lo`,
`flexMerge`, `del_lo` with their correctness specs, the `BraunArray` flex
operations and their specs (both for arrays built from a list and for
arbitrary invariant arrays), `del_lo2` (Exercise 11.6, an equivalent
`del_lo` that avoids the trailing `flexMerge`), and the running-time
bounds for §11.4 (`Tdel_hi`, `Tadd_lo`, `TflexMerge`, `Tdel_lo`).

## Cost model

Each `T*` function counts one unit per call. `TflexMerge` recurses on
`flexMerge l r` (the node's right child), matching `flexMerge`, and
`Tdel_lo` is one plus `TflexMerge`. All four are logarithmic on Braun
trees. The counters measure calls of these functions, not
allocation, traversal, or total runtime.

## Reference

Tobias Nipkow (ed.), *Functional Data Structures and Algorithms*
(ACM Books, 2025; text version of July 27, 2026). The same
development is formalised in Isabelle in the Isabelle
distribution's `HOL-Data_Structures` theories (`Braun_Tree.thy`,
`Array_Braun.thy`, `Array_Specs.thy`).
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean
namespace BraunTree

variable {α : Type u}

/-- `del_hi n t`: delete the element with the largest index from a tree
of size `n` (book §11.4, `del_hi`). -/
def del_hi : ℕ → Tree α → Tree α
  | _, .Leaf => .Leaf
  | n, .Node l x r =>
      if n = 1 then .Leaf
      else if n % 2 = 0 then .Node (del_hi (n / 2) l) x r
      else .Node l x (del_hi (n / 2) r)

/-- `add_lo x t`: prepend `x` (book §11.4, `add_lo`). -/
def add_lo : α → Tree α → Tree α
  | x, .Leaf => .Node .Leaf x .Leaf
  | x, .Node l a r => .Node (add_lo a r) x l

/-- `flexMerge l r`: the tree with list `List.interleave (list l) (list r)`
(book §11.4, `flexMerge`). -/
def flexMerge : Tree α → Tree α → Tree α
  | .Leaf, r => r
  | .Node l a r, r' => .Node r' a (flexMerge l r)

/-- `del_lo t`: delete the first element (book §11.4, `del_lo`). -/
def del_lo : Tree α → Tree α
  | .Leaf => .Leaf
  | .Node l _ r => flexMerge l r

/-- `(a :: l).dropLast = a :: l.dropLast` for `l ≠ []`. -/
theorem dropLast_cons_of_ne {a : α} {l : List α} (h : l ≠ []) :
    (a :: l).dropLast = a :: l.dropLast := by
  cases l with
  | nil => exact absurd rfl h
  | cons b l' => rfl

/-- `butlast_interleave`: deleting the last element of a `List.interleave`. -/
theorem butlast_interleave (xs ys : List α) :
    (List.interleave xs ys).dropLast
      = if ys.length < xs.length then List.interleave xs.dropLast ys
        else List.interleave xs ys.dropLast := by
  refine interleave_ind (P := fun xs ys =>
    (List.interleave xs ys).dropLast
      = if ys.length < xs.length then List.interleave xs.dropLast ys
        else List.interleave xs ys.dropLast) ?_ ?_ xs ys
  · intro ys; simp
  · intro a xs ys ih
    have hlen : (a :: xs).length = xs.length + 1 := rfl
    by_cases hsp : List.interleave ys xs = []
    · have hnil : ([ ] : List α).length = 0 := rfl
      have h1 : ys = [] := by
        have hl := congrArg List.length hsp
        rw [List.length_interleave] at hl
        exact List.eq_nil_of_length_eq_zero (by omega)
      have h2 : xs = [] := by
        have hl := congrArg List.length hsp
        rw [List.length_interleave] at hl
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst h1; subst h2
      simp
    · have hpos : 0 < (List.interleave ys xs).length :=
        Nat.pos_of_ne_zero (by
          intro hc; exact hsp (List.eq_nil_of_length_eq_zero hc))
      rw [List.length_interleave] at hpos
      have hLHS : (List.interleave (a :: xs) ys).dropLast
          = a :: (List.interleave ys xs).dropLast := by
        simp only [List.interleave]
        exact dropLast_cons_of_ne hsp
      rw [hLHS, ih]
      by_cases hcase : ys.length < (a :: xs).length
      · have hxs : xs ≠ [] := by
          rintro rfl
          simp only [List.length_nil, Nat.add_zero] at hpos
          simp only [List.length_cons, List.length_nil] at hcase
          omega
        rw [ite_eq_right (by omega : ¬ xs.length < ys.length), ite_eq_left hcase,
          dropLast_cons_of_ne hxs]
        simp only [List.interleave]
      · have hlt : xs.length < ys.length := by
          have hlen : (a :: xs).length = xs.length + 1 := rfl; omega
        rw [ite_eq_left hlt, ite_eq_right hcase]
        simp only [List.interleave]

/-- `list_merge` + `braun_merge`: `flexMerge` interleaves the lists and
preserves Braun-ness (for the two children of a Braun node). -/
theorem flexMerge_spec {l r : Tree α} {x : α} (h : braun (Tree.Node l x r)) :
    braun (flexMerge l r) ∧ list (flexMerge l r) = List.interleave (list l) (list r)
      ∧ size (flexMerge l r) = size l + size r := by
  induction l generalizing r x with
  | Leaf =>
    obtain ⟨-, -, hbr⟩ := braun_node.mp h
    refine ⟨hbr, by simp [flexMerge, list], by simp [flexMerge, size]⟩
  | Node l1 a r1 ihl ihr =>
    obtain ⟨hsz, hbl, hbr⟩ := braun_node.mp h
    obtain ⟨hb1, hl1, hs1⟩ := ihl (r := r1) (x := a) hbl
    refine ⟨?_, ?_, ?_⟩
    · exact braun_node.mpr
        ⟨by have h1 : size (Tree.Node l1 a r1) = size l1 + size r1 + 1 := rfl; omega,
          hbr, hb1⟩
    · change a :: List.interleave (list r) (list (flexMerge l1 r1))
          = List.interleave (list (Tree.Node l1 a r1)) (list r)
      rw [hl1]
      simp only [list, List.interleave]
    · change size r + size (flexMerge l1 r1) + 1
          = size (Tree.Node l1 a r1) + size r
      rw [hs1]; simp only [size_node]; omega

/-- `list_del_lo` + `braun_del_lo`: deleting the first element of
a Braun tree keeps it Braun, gives the tail of the list, and drops
the size by one. -/
theorem del_lo_spec {t : Tree α} (h : braun t) :
    braun (del_lo t) ∧ list (del_lo t) = (list t).tail
      ∧ size (del_lo t) = size t - 1 := by
  cases t with
  | Leaf =>
    refine ⟨braun_leaf, by simp [del_lo, list], by simp [del_lo, size]⟩
  | Node l a r =>
    obtain ⟨hsz, hbl, hbr⟩ := braun_node.mp h
    obtain ⟨hb, hl, hs⟩ :=
      flexMerge_spec (l := l) (r := r) (x := a) (braun_node.mpr ⟨hsz, hbl, hbr⟩)
    refine ⟨hb, ?_, ?_⟩
    · change list (flexMerge l r) = (list (Tree.Node l a r)).tail
      rw [hl, show (list (Tree.Node l a r)).tail = List.interleave (list l) (list r) from rfl]
    · change size (flexMerge l r) = size (Tree.Node l a r) - 1
      rw [hs]; simp only [size_node]; omega

/-- `list_add_lo` + `braun_add_lo`: prepending to a Braun tree
keeps it Braun, gives `x :: list t`, and grows the size by one. -/
theorem add_lo_spec {t : Tree α} (h : braun t) (x : α) :
    braun (add_lo x t) ∧ list (add_lo x t) = x :: list t
      ∧ size (add_lo x t) = size t + 1 := by
  induction t generalizing x with
  | Leaf =>
    refine ⟨?_, ?_, ?_⟩ <;> simp [add_lo, list, size, braun_node, braun]
  | Node l a r ihl ihr =>
    obtain ⟨hsz, hbl, hbr⟩ := braun_node.mp h
    obtain ⟨hb1, hl1, hs1⟩ := ihr hbr a
    refine ⟨?_, ?_, ?_⟩
    · exact braun_node.mpr
        ⟨by omega, hb1, hbl⟩
    · change x :: List.interleave (list (add_lo a r)) (list l)
          = x :: (a :: List.interleave (list l) (list r))
      rw [hl1]
      simp only [List.interleave]
    · change size (add_lo a r) + size l + 1 = size (Tree.Node l a r) + 1
      rw [hs1]; simp only [size_node]; omega

/-- **(11.6)** `braun_del_hi` + `list_del_hi`: deleting the last
element of a Braun tree keeps it Braun, gives `dropLast` of the
list, and drops the size by one. -/
theorem del_hi_spec {t : Tree α} (h : braun t) :
    braun (del_hi (size t) t) ∧ list (del_hi (size t) t) = (list t).dropLast
      ∧ size (del_hi (size t) t) = size t - 1 := by
  induction t with
  | Leaf =>
    refine ⟨braun_leaf, by simp [del_hi, list], by simp [del_hi, size]⟩
  | Node l a r ihl ihr =>
    obtain ⟨hsz, hbl, hbr⟩ := braun_node.mp h
    by_cases hn1 : size (Tree.Node l a r) = 1
    · have hl0 : l = .Leaf := by
        have h1 : size l = 0 := by
          have hs : size (Tree.Node l a r) = size l + size r + 1 := rfl; omega
        exact size_eq_zero_iff.mp h1
      have hr0 : r = .Leaf := by
        have h1 : size r = 0 := by
          have hs : size (Tree.Node l a r) = size l + size r + 1 := rfl; omega
        exact size_eq_zero_iff.mp h1
      subst hl0; subst hr0
      refine ⟨braun_leaf, ?_, ?_⟩
      · change list (del_hi 1 (Tree.Node .Leaf a .Leaf))
            = (list (Tree.Node .Leaf a .Leaf)).dropLast
        simp [del_hi, list]
      · change size (del_hi 1 (Tree.Node .Leaf a .Leaf))
            = size (Tree.Node .Leaf a .Leaf) - 1
        simp [del_hi, size]
    · by_cases hpar : size (Tree.Node l a r) % 2 = 0
      · have hsl : size l = size r + 1 := by
          have hs : size (Tree.Node l a r) = size l + size r + 1 := rfl; omega
        have hk : size (Tree.Node l a r) / 2 = size l := by
          have hs : size (Tree.Node l a r) = size l + size r + 1 := rfl; omega
        obtain ⟨hb1, hl1, hs1⟩ := ihl hbl
        have e : del_hi (size (Tree.Node l a r)) (Tree.Node l a r)
            = Tree.Node (del_hi (size l) l) a r := by
          simp only [del_hi, ite_eq_right hn1, ite_eq_left hpar, hk]
        rw [e]
        refine ⟨?_, ?_, ?_⟩
        · exact braun_node.mpr ⟨by omega, hb1, hbr⟩
        · change a :: List.interleave (list (del_hi (size l) l)) (list r)
              = (a :: List.interleave (list l) (list r)).dropLast
          rw [hl1]
          have hne : List.interleave (list l) (list r) ≠ [] := by
            intro hc
            have hl := congrArg List.length hc
            rw [List.length_interleave, list_length, list_length] at hl
            simp only [List.length_nil] at hl
            have hs : size (Tree.Node l a r) = size l + size r + 1 := rfl; omega
          rw [dropLast_cons_of_ne hne, butlast_interleave,
            ite_eq_left (by rw [list_length, list_length]; omega)]
        · simp only [size_node]; omega
      · have hsl : size l = size r := by
          have hs : size (Tree.Node l a r) = size l + size r + 1 := rfl; omega
        have hk : size (Tree.Node l a r) / 2 = size r := by
          have hs : size (Tree.Node l a r) = size l + size r + 1 := rfl; omega
        obtain ⟨hb2, hl2, hs2⟩ := ihr hbr
        have e : del_hi (size (Tree.Node l a r)) (Tree.Node l a r)
            = Tree.Node l a (del_hi (size r) r) := by
          simp only [del_hi, ite_eq_right hn1, ite_eq_right hpar, hk]
        rw [e]
        refine ⟨?_, ?_, ?_⟩
        · exact braun_node.mpr ⟨by omega, hbl, hb2⟩
        · change a :: List.interleave (list l) (list (del_hi (size r) r))
              = (a :: List.interleave (list l) (list r)).dropLast
          rw [hl2]
          have hne : List.interleave (list l) (list r) ≠ [] := by
            intro hc
            have hl := congrArg List.length hc
            rw [List.length_interleave, list_length, list_length] at hl
            simp only [List.length_nil] at hl
            have hn : size (Tree.Node l a r) = 1 := by
              have hs : size (Tree.Node l a r) = size l + size r + 1 := rfl; omega
            exact hn1 hn
          rw [dropLast_cons_of_ne hne, butlast_interleave,
            ite_eq_right (by rw [list_length, list_length]; omega)]
        · simp only [size_node]; omega

/-- Prepend `x` to a flexible array: the tree is `add_lo` and the
cached size grows by one. -/
def BraunArray.add_lo (a : BraunArray α) (x : α) : BraunArray α :=
  ⟨BraunTree.add_lo x a.tree, a.n + 1⟩

/-- Delete the first element of an array: the tree is `del_lo`
and the cached size drops by one. -/
def BraunArray.del_lo (a : BraunArray α) : BraunArray α := ⟨BraunTree.del_lo a.tree, a.n - 1⟩

/-- Append an element to an array: the tree is `update1` at the
end index and the cached size grows by one. -/
def BraunArray.add_hi (a : BraunArray α) (x : α) : BraunArray α :=
  ⟨update1 x (a.n + 1) a.tree, a.n + 1⟩

/-- Delete the last element of an array: the tree is `del_hi`
and the cached size drops by one. -/
def BraunArray.del_hi (a : BraunArray α) : BraunArray α := ⟨BraunTree.del_hi a.n a.tree, a.n - 1⟩

/-- (add_lo), (add_lo-inv): flexible-array prepend on an array
built from a list: the list becomes `x :: xs` and the invariant
(Braun tree, cached size) is preserved. -/
theorem flex_add_lo (xs : List α) (x : α) :
    ((BraunArray.ofList xs).add_lo x).toList = x :: xs ∧
    braun (((BraunArray.ofList xs).add_lo x).tree) ∧
    size (((BraunArray.ofList xs).add_lo x).tree) = ((BraunArray.ofList xs).add_lo x).n := by
  change list (add_lo x (ofList xs)) = x :: xs ∧ braun (add_lo x (ofList xs))
    ∧ size (add_lo x (ofList xs)) = xs.length + 1
  obtain ⟨hb, hl, hs⟩ := add_lo_spec (ofList_braun xs) x
  refine ⟨?_, hb, ?_⟩
  · rw [hl, ofList_list]
  · rw [hs, ofList_size]

/-- (del_lo), (del_lo-inv): flexible-array delete-first. -/
theorem flex_del_lo (xs : List α) :
    ((BraunArray.ofList xs).del_lo).toList = xs.tail ∧
    braun (((BraunArray.ofList xs).del_lo).tree) ∧
    size (((BraunArray.ofList xs).del_lo).tree) = ((BraunArray.ofList xs).del_lo).n := by
  change list (del_lo (ofList xs)) = xs.tail ∧ braun (del_lo (ofList xs))
    ∧ size (del_lo (ofList xs)) = xs.length - 1
  obtain ⟨hb, hl, hs⟩ := del_lo_spec (ofList_braun xs)
  refine ⟨?_, hb, ?_⟩
  · rw [hl, ofList_list]
  · rw [hs, ofList_size]

/-- (add_hi), (add_hi-inv): flexible-array append. -/
theorem flex_add_hi (xs : List α) (x : α) :
    ((BraunArray.ofList xs).add_hi x).toList = xs ++ [x] ∧
    braun (((BraunArray.ofList xs).add_hi x).tree) ∧
    size (((BraunArray.ofList xs).add_hi x).tree) = ((BraunArray.ofList xs).add_hi x).n := by
  change list (update1 x (xs.length + 1) (ofList xs)) = xs ++ [x] ∧
    braun (update1 x (xs.length + 1) (ofList xs)) ∧
    size (update1 x (xs.length + 1) (ofList xs)) = xs.length + 1
  rw [← ofList_size xs]
  obtain ⟨hs, hb, hl⟩ := add_hi_spec (ofList_braun xs) x
  rw [ofList_list] at hl
  exact ⟨hl, hb, hs⟩

/-- (del_hi), (del_hi-inv): flexible-array delete-last. -/
theorem flex_del_hi (xs : List α) :
    ((BraunArray.ofList xs).del_hi).toList = xs.dropLast ∧
    braun (((BraunArray.ofList xs).del_hi).tree) ∧
    size (((BraunArray.ofList xs).del_hi).tree) = ((BraunArray.ofList xs).del_hi).n := by
  change list (del_hi xs.length (ofList xs)) = xs.dropLast ∧
    braun (del_hi xs.length (ofList xs)) ∧
    size (del_hi xs.length (ofList xs)) = xs.length - 1
  rw [← ofList_size xs]
  obtain ⟨hb, hl, hs⟩ := del_hi_spec (ofList_braun xs)
  rw [ofList_list] at hl
  exact ⟨hl, hb, hs⟩

/-- (add_lo), (add_lo-inv) for an arbitrary invariant array:
prepending gives `x :: a.toList` and preserves the invariant. -/
theorem flex_add_lo_invar {a : BraunArray α} (h : a.invar) (x : α) :
    ((a.add_lo x).toList = x :: a.toList) ∧ (a.add_lo x).invar := by
  obtain ⟨hb, hsz⟩ := h
  obtain ⟨hb', hl, hs⟩ := add_lo_spec hb x
  refine ⟨?_, ?_⟩
  · change list (add_lo x a.tree) = x :: list a.tree
    exact hl
  · change braun (add_lo x a.tree) ∧ a.n + 1 = size (add_lo x a.tree)
    exact ⟨hb', by omega⟩

/-- (del_lo), (del_lo-inv) for an arbitrary invariant array:
deleting the first element gives `a.toList.tail` and preserves the
invariant. -/
theorem flex_del_lo_invar {a : BraunArray α} (h : a.invar) :
    (a.del_lo.toList = a.toList.tail) ∧ (a.del_lo).invar := by
  obtain ⟨hb, hsz⟩ := h
  obtain ⟨hb', hl, hs⟩ := del_lo_spec hb
  refine ⟨?_, ?_⟩
  · change list (del_lo a.tree) = (list a.tree).tail
    exact hl
  · change braun (del_lo a.tree) ∧ a.n - 1 = size (del_lo a.tree)
    exact ⟨hb', by omega⟩

/-- (add_hi), (add_hi-inv) for an arbitrary invariant array:
appending gives `a.toList ++ [x]` and preserves the invariant. -/
theorem flex_add_hi_invar {a : BraunArray α} (h : a.invar) (x : α) :
    ((a.add_hi x).toList = a.toList ++ [x]) ∧ (a.add_hi x).invar := by
  obtain ⟨hb, hsz⟩ := h
  have h1 : a.n + 1 = size a.tree + 1 := by omega
  obtain ⟨hs, hb', hl⟩ := add_hi_spec hb x
  refine ⟨?_, ?_⟩
  · change list (update1 x (a.n + 1) a.tree) = list a.tree ++ [x]
    rw [h1]
    exact hl
  · change braun (update1 x (a.n + 1) a.tree) ∧ a.n + 1 = size (update1 x (a.n + 1) a.tree)
    rw [h1]
    exact ⟨hb', by omega⟩

/-- (del_hi), (del_hi-inv) for an arbitrary invariant array:
deleting the last element gives `a.toList.dropLast` and preserves
the invariant. -/
theorem flex_del_hi_invar {a : BraunArray α} (h : a.invar) :
    (a.del_hi.toList = a.toList.dropLast) ∧ (a.del_hi).invar := by
  obtain ⟨hb, hsz⟩ := h
  obtain ⟨hb', hl, hs⟩ := del_hi_spec hb
  refine ⟨?_, ?_⟩
  · change list (del_hi a.n a.tree) = (list a.tree).dropLast
    rw [hsz]
    exact hl
  · change braun (del_hi a.n a.tree) ∧ a.n - 1 = size (del_hi a.n a.tree)
    rw [hsz]
    exact ⟨hb', by omega⟩

/-- **Exercise 11.6.** `del_lo2`: delete the first element without any
auxiliary function (cf. `del_lo`, which goes through `flexMerge`). -/
def del_lo2 : Tree α → Tree α
  | .Leaf => .Leaf
  | .Node .Leaf _ r => r
  | .Node (.Node l1 x1 r1) _x r => .Node r x1 (del_lo2 (.Node l1 x1 r1))
termination_by t => size t
decreasing_by simp only [size]; omega

/-- Auxiliary: `del_lo2` agrees with `del_lo` on trees of a given size. -/
private theorem del_lo2_eq_aux : ∀ (n : ℕ) (t : Tree α), size t = n → del_lo2 t = del_lo t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t hsize
    cases t with
    | Leaf => simp [del_lo2, del_lo]
    | Node l x r =>
      cases l with
      | Leaf => simp [del_lo2, del_lo, flexMerge]
      | Node l1 x1 r1 =>
        have hlt : size (.Node l1 x1 r1) < n := by
          have hs2 : size (.Node l1 x1 r1) = size l1 + size r1 + 1 := rfl
          simp only [size] at hsize
          omega
        have hih := ih _ hlt _ rfl
        rw [del_lo2.eq_3, hih]
        simp only [del_lo, flexMerge]

/-- **Exercise 11.6.** `del_lo2 t = del_lo t`. -/
theorem del_lo2_eq (t : Tree α) : del_lo2 t = del_lo t :=
  del_lo2_eq_aux (size t) t rfl

/-- `Tdel_hi n t`: running time of `del_hi n t` (1 per call). -/
def Tdel_hi : ℕ → Tree α → ℕ
  | _, .Leaf => 1
  | n, .Node l _ r =>
    if n = 1 then 1
    else if n % 2 = 0 then 1 + Tdel_hi (n / 2) l
    else 1 + Tdel_hi (n / 2) r

/-- **(§11.4)** `del_hi` descends along one branch: `Tdel_hi n t ≤ h t + 1`. -/
theorem Tdel_hi_le (n : ℕ) (t : Tree α) : Tdel_hi n t ≤ height t + 1 := by
  induction t generalizing n with
  | Leaf => simp [Tdel_hi]
  | Node l x r ihl ihr =>
    by_cases hn1 : n = 1
    · subst hn1
      have e : Tdel_hi 1 (Tree.Node l x r) = 1 := by simp [Tdel_hi]
      rw [e]
      have hh : height (Tree.Node l x r) = max (height l) (height r) + 1 := rfl
      omega
    · by_cases hpar : n % 2 = 0
      · have e : Tdel_hi n (Tree.Node l x r) = 1 + Tdel_hi (n / 2) l := by
          simp [Tdel_hi, hn1, hpar]
        rw [e]
        have hih := ihl (n / 2)
        have hle : height l ≤ max (height l) (height r) := Nat.le_max_left _ _
        have hh : height (Tree.Node l x r) = max (height l) (height r) + 1 := rfl
        omega
      · have e : Tdel_hi n (Tree.Node l x r) = 1 + Tdel_hi (n / 2) r := by
          simp [Tdel_hi, hn1, hpar]
        rw [e]
        have hih := ihr (n / 2)
        have hle : height r ≤ max (height l) (height r) := Nat.le_max_right _ _
        have hh : height (Tree.Node l x r) = max (height l) (height r) + 1 := rfl
        omega

/-- `Tadd_lo t`: running time of `add_lo x t` (1 per call; independent of `x`). -/
def Tadd_lo : Tree α → ℕ
  | .Leaf => 1
  | .Node _ _ r => 1 + Tadd_lo r

/-- **(§11.4)** `add_lo` descends along one branch: `Tadd_lo t ≤ h t + 1`. -/
theorem Tadd_lo_le (t : Tree α) : Tadd_lo t ≤ height t + 1 := by
  induction t with
  | Leaf => simp [Tadd_lo]
  | Node l x r ihl ihr =>
    change 1 + Tadd_lo r ≤ height (Tree.Node l x r) + 1
    have hh : height (Tree.Node l x r) = max (height l) (height r) + 1 := rfl
    have hle : height r ≤ max (height l) (height r) := Nat.le_max_right _ _
    omega

/-- `TflexMerge t₁ t₂`: running time of `flexMerge t₁ t₂` (1 per call). -/
def TflexMerge : Tree α → Tree α → ℕ
  | .Leaf, _ => 1
  | .Node l _ r, _ => 1 + TflexMerge l r

/-- **(§11.4)** `flexMerge` descends along one branch of its first argument:
`TflexMerge t₁ t₂ ≤ h t₁ + 1`. -/
theorem TflexMerge_le (t₁ t₂ : Tree α) : TflexMerge t₁ t₂ ≤ height t₁ + 1 := by
  induction t₁ generalizing t₂ with
  | Leaf => simp [TflexMerge]
  | Node l x r ihl ihr =>
    change 1 + TflexMerge l r ≤ height (Tree.Node l x r) + 1
    have hih := ihl r
    have hle : height l ≤ max (height l) (height r) := Nat.le_max_left _ _
    have hh : height (Tree.Node l x r) = max (height l) (height r) + 1 := rfl
    omega

/-- `Tdel_lo t`: running time of `del_lo t` (1 per call). -/
def Tdel_lo : Tree α → ℕ
  | .Leaf => 1
  | .Node l _ r => 1 + TflexMerge l r

/-- **(§11.4)** `del_lo` is one `flexMerge` along one branch:
`Tdel_lo t ≤ h t + 1`. -/
theorem Tdel_lo_le (t : Tree α) : Tdel_lo t ≤ height t + 1 := by
  induction t with
  | Leaf => simp [Tdel_lo]
  | Node l x r ihl ihr =>
    change 1 + TflexMerge l r ≤ height (Tree.Node l x r) + 1
    have hm := TflexMerge_le l r
    have hle : height l ≤ max (height l) (height r) := Nat.le_max_left _ _
    have hh : height (Tree.Node l x r) = max (height l) (height r) + 1 := rfl
    omega

/-- **(§11.4)** `del_hi` is logarithmic on Braun trees. -/
theorem Tdel_hi_le_braun {n : ℕ} {t : Tree α} (h : braun t) :
    Tdel_hi n t ≤ Nat.log2 (size t) + 2 := by
  have h1 := Tdel_hi_le n t
  have h2 := height_add_one_le_log2_add_two h
  omega

/-- **(§11.4)** `add_lo` is logarithmic on Braun trees. -/
theorem Tadd_lo_le_braun {t : Tree α} (h : braun t) :
    Tadd_lo t ≤ Nat.log2 (size t) + 2 := by
  have h1 := Tadd_lo_le t
  have h2 := height_add_one_le_log2_add_two h
  omega

/-- **(§11.4)** `flexMerge` is logarithmic (in its first argument) on Braun trees. -/
theorem TflexMerge_le_braun {t₁ t₂ : Tree α} (h : braun t₁) :
    TflexMerge t₁ t₂ ≤ Nat.log2 (size t₁) + 2 := by
  have h1 := TflexMerge_le t₁ t₂
  have h2 := height_add_one_le_log2_add_two h
  omega

/-- **(§11.4)** `del_lo` is logarithmic on Braun trees. -/
theorem Tdel_lo_le_braun {t : Tree α} (h : braun t) :
    Tdel_lo t ≤ Nat.log2 (size t) + 2 := by
  have h1 := Tdel_lo_le t
  have h2 := height_add_one_le_log2_add_two h
  omega

end BraunTree
end Cslib.Algorithms.Lean
