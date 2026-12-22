/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.MinimaxSearch.Probes
import Mathlib.Data.List.MinMax

/-!
# Interval table for minimax ordered search

Rows are indexed by interval length and columns by starting index. Each cell stores a
cost and an attaining tree. Every candidate shares its two finished child cells; the
algorithm does not enumerate tree shapes or rebuild the dynamic program inside a lookup.
-/

public section

namespace Cslib.Algorithms.Lean.MinimaxSearch

open BinarySearchTree

variable {α C : Type*}

/-- **Original keys on a half-open interval.** List the supplied key at each index from
`a` up to but not including `a+d`. A probe in a subproblem keeps its original key and toll.

Source: ordered-path specialization of Dereniowski and Wrosz,
[§1.1](https://arxiv.org/pdf/2401.13747v1#page=2); the indexing is given here. -/
@[expose] def slice (key : ℕ → α) (a d : ℕ) : List α := (List.range' a d).map key

private lemma cut (key : ℕ → α) (a d i : ℕ) (h : i < d) :
    slice key a d = slice key a i ++ key (a+i) :: slice key (a+i+1) (d-1-i) := by
  have eq : d = i + ((d-1-i)+1) := by omega
  conv_lhs => rw [eq]; unfold slice; rw [← List.range'_append_1,List.range'_succ,List.map_append]
  rfl

private abbrev Cell (C α : Type*) := C × BinaryTree α
private abbrev Grid (C α : Type*) := Array (Array (Cell C α))

section
variable [AddCommMonoid C] [LinearOrder C]

private def lookup (D : Grid C α) (d a : ℕ) : Cell C α :=
  ((D[d]?.getD #[])[a]?).getD (0,.nil)

private def candidate (w : α → C) (key : ℕ → α) (D : Grid C α) (a len i : ℕ) : Cell C α :=
  let l := lookup D i a
  let r := lookup D (len-1-i) (a+i+1)
  let q := key (a+i)
  (w q + max l.1 r.1, .node q l.2 r.2)

private def cell (w : α → C) (key : ℕ → α) (D : Grid C α) (a : ℕ) : ℕ → Cell C α
  | 0 => (0,.nil)
  | d+1 =>
    let roots := (List.range (d+1)).map (candidate w key D a (d+1))
    roots.minOn Prod.fst (by simp [roots])

/-- **Materialized interval rows.** The first `k` rows cover lengths `0` through `k-1`.
Row `d` stores the `n-d+1` in-bounds starting positions for `d ≤ n`. At an empty interval
store zero and the empty tree. Otherwise try each pivot, paying its toll plus the worse
child cost, and store one minimizing labeled tree. Only the first `n+1` rows are needed.

Source: exact interval construction here for the worst-target probe objective defined by
Dereniowski and Wrosz, [§1.1](https://arxiv.org/pdf/2401.13747v1#page=2). -/
def rows (w : α → C) (key : ℕ → α) (n : ℕ) : ℕ → Array (Array (C × BinaryTree α))
  | 0 => #[]
  | k+1 =>
    let D := rows w key n k
    D.push (Array.ofFn fun a : Fin (n+1-k) => cell w key D a k)

/-- **Read a saved interval.** Look up row `d` and start `a`. An out-of-range index
returns the empty default; the interval theorem only uses valid cells.

Source: table interface given here for the ordered specialization of Dereniowski and
Wrosz, [§1.1](https://arxiv.org/pdf/2401.13747v1#page=2). -/
def entry (D : Array (Array (C × BinaryTree α))) (d a : ℕ) : C × BinaryTree α := lookup D d a

private lemma size_rows (w : α → C) (key : ℕ → α) (n k) : (rows w key n k).size = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rows,ih]

/-- **Shape of the triangular table.** After building `k` layers there are exactly `k`
rows, and row `d < k` has `n+1-d` starts (truncated at zero). Thus the full table does
not allocate a separate square matrix for each interval length.

Source: storage invariant proved here for the ordered-path specialization of Dereniowski
and Wrosz, [§1.1](https://arxiv.org/pdf/2401.13747v1#page=2). -/
theorem rows_shape (w : α → C) (key : ℕ → α) (n k) : (rows w key n k).size = k ∧
    ∀ d < k, ((rows w key n k)[d]?.getD #[]).size = n+1-d := by
  refine ⟨size_rows ..,?_⟩; induction k with
  | zero => intro d h; omega
  | succ k ih =>
    intro d h; by_cases last : d = k
    · subst d
      simp only [rows,Array.getElem?_push,size_rows,ite_true,Option.getD_some,Array.size_ofFn]
    · simp only [rows,Array.getElem?_push,size_rows,ite_eq_right last]; exact ih _ (by omega)

private def Good (w : α → C) (key : ℕ → α) (a d : ℕ) (z : Cell C α) :=
  inorder z.2 = slice key a d ∧ peak w z.2 = z.1 ∧
  ∀ U, inorder U = slice key a d → z.1 ≤ peak w U

variable [IsOrderedAddMonoid C]

private theorem good_cell {w : α → C} {key : ℕ → α} {D : Grid C α} {a d n}
    (bound : a + d ≤ n) (prev : ∀ e < d, ∀ s, s + e ≤ n → Good w key s e (lookup D e s)) :
    Good w key a d (cell w key D a d) := by
  cases d with
  | zero =>
    refine ⟨rfl,rfl,?_⟩; intro U same; cases U with
    | nil => exact le_rfl
    | node k l r => simp [slice] at same
  | succ m =>
    let cand := candidate w key D a (m+1)
    let opts := (List.range (m+1)).map cand
    have pos : opts ≠ [] := by simp [opts]
    let best := opts.minOn Prod.fst pos
    obtain ⟨i,hi,win⟩ := List.mem_map.mp (show best ∈ opts from List.minOn_mem)
    have li := List.mem_range.mp hi
    have parts (j : ℕ) (jlt : j < m+1) := And.intro (prev j jlt a (by omega))
      (prev (m+1-1-j) (by omega) (a+j+1) (by omega))
    obtain ⟨⟨lels,lcost,_⟩,⟨rels,rcost,_⟩⟩ := parts i li
    simp only [Nat.add_sub_cancel] at rels rcost
    change Good w key a (m+1) best; refine ⟨?_,?_,?_⟩
    · rw [← win]; simp [cand,candidate,lels,rels,cut key a (m+1) i li]
    · rw [← win]; simp [cand,candidate,peak,lcost,rcost]
    · intro U same; cases U with
      | nil => simp [slice,List.range'_succ] at same
      | node q L R =>
        rw [inorder_node] at same; let j := (inorder L).length
        have len := congrArg List.length same; simp [slice] at len
        have small : j < m+1 := by dsimp [j]; omega
        rw [cut key a (m+1) j small] at same
        obtain ⟨lEq,others⟩ := List.append_inj same (by simp [j,slice])
        obtain ⟨rfl,rEq⟩ := List.cons.inj others
        obtain ⟨left,right⟩ := parts j small
        have ub := max_le_max (left.2.2 _ lEq) (right.2.2 _ rEq)
        have mem : cand j ∈ opts := List.mem_map_of_mem (List.mem_range.mpr small)
        exact (List.apply_minOn_le_of_mem (f := Prod.fst) mem).trans (add_le_add_right ub _)

/-- **Optimality at every valid table cell.** Its tree has exactly the original interval
as its inorder traversal, attains the recorded weighted height, and no binary tree with
that inorder has smaller height. No monotone-root hypothesis is used.

Source: the interval optimality proof is given here for the path search objective in
Dereniowski and Wrosz, [§1.1](https://arxiv.org/pdf/2401.13747v1#page=2). -/
theorem entry_spec (w : α → C) (key : ℕ → α) (n k d a : ℕ) (row : d < k) (bound : a + d ≤ n) :
    let z := entry (rows w key n k) d a
    inorder z.2 = slice key a d ∧ peak w z.2 = z.1 ∧
    ∀ U, inorder U = slice key a d → z.1 ≤ peak w U := by
  change Good w key a d (lookup (rows w key n k) d a); induction k generalizing d a with
  | zero => omega
  | succ k ih =>
    by_cases last : d = k
    · subst d
      have eq : lookup (rows w key n (k+1)) k a = cell w key (rows w key n k) a k := by
        simp only [lookup,rows,Array.getElem?_push,size_rows,ite_true,Option.getD_some,
          Array.getElem?_ofFn,dite_eq_left (show a < n+1-k by omega)]
      rw [eq]; exact good_cell bound (fun e he s hs => ih e s he hs)
    · have eq : lookup (rows w key n (k+1)) d a = lookup (rows w key n k) d a := by
        simp only [lookup,rows,Array.getElem?_push,size_rows,ite_eq_right last]
      rw [eq]; exact ih _ _ (by omega) bound

end

end Cslib.Algorithms.Lean.MinimaxSearch
