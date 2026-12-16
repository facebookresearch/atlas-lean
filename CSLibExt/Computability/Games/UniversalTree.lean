/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Notation

/-!
# Universal trees

An ordered rooted tree of height `h` has all its leaves at depth `h`: a tree of height `0` is a
leaf, and a tree of height `h + 1` is a nonempty finite ordered list of trees of height `h`. The
*size* of a tree is its number of leaves. A tree *embeds* into another when both are leaves, or
when the children of the first embed, in order, into a subsequence of the children of the second.
A tree is *(n, h)-universal* when every tree of size `n` and height `h` embeds into it.

## Main results

* `complete_tree_universal`: for `0 < n`, the complete tree of height `h` in which every internal
  node has exactly `n` children has height `h`, is `(n, h)`-universal and has size `n ^ h`.

Universality follows from a stronger statement, `embeds_completeTree_of_size_le`: every tree of
height `h` with at most `n` leaves embeds into that complete tree. The proof is by induction on
`h`: a tree of height `h + 1` with at most `n` leaves has at most `n` children, since each child
has at least one leaf, and each child has at most `n` leaves, so its `j`-th child embeds into the
`j`-th of the `n` copies below the root.

The declarations live in the namespace `Cslib.UniversalTreeWanted`, where they were first stated,
so that their names stay fixed.
-/

@[expose] public section

namespace Cslib.UniversalTreeWanted

/-- **Ordered rooted trees.** A tree is a leaf, or an internal node carrying a
finite ordered list of children. -/
public inductive Tree : Type
  | leaf : Tree
  | node : List Tree → Tree

/-- **Height of a tree.** A leaf has height `0`, and a node has height
`h + 1` when it has a nonempty list of children, all of height `h`, so
that all leaves sit at the same depth `h`. -/
public inductive HasHeight : Tree → ℕ → Prop
  | leaf : HasHeight .leaf 0
  | node {ts : List Tree} {h : ℕ} (hne : ts ≠ []) (hall : ∀ t ∈ ts, HasHeight t h) :
      HasHeight (.node ts) (h + 1)

/-- **Size of a tree.** The size of a tree is its number of leaves: `1` for a
leaf, and the sum of the children's sizes for a node. -/
public def Tree.size : Tree → ℕ
  | .leaf => 1
  | .node ts => (ts.map size).sum

/-- **Embedding of trees.** A leaf embeds into a leaf, and a node with
children `ts` embeds into a node with children `Ts` when there is a
strictly monotone index map `f`, picking out indices
`i_1 < ⋯ < i_k`, such that each child `ts[j]` embeds into `Ts[f j]`.
Source: N. Fijalkow (ed.), *Games on Graphs*, Chapter 2, Section 2.5;
W. Czerwiński, L. Daviaud, N. Fijalkow, M. Jurdziński, R. Lazić and
P. Parys, "Universal trees grow inside separating automata", *SODA
2019*, Section 2. -/
public inductive Embeds : Tree → Tree → Prop
  | leaf : Embeds .leaf .leaf
  | node {ts Ts : List Tree} (f : Fin ts.length → Fin Ts.length)
      (hmono : ∀ a b, a < b → f a < f b) (h : ∀ j, Embeds ts[j] Ts[f j]) :
      Embeds (.node ts) (.node Ts)

/-- **Universal trees.** A tree is `(n, h)`-universal when every tree of size
`n` and height `h` embeds into it.
Source: N. Fijalkow (ed.), *Games on Graphs*, Chapter 2, Definition 2.2;
W. Czerwiński et al., "Universal trees grow inside separating automata",
*SODA 2019*, Section 2. -/
public def IsUniversal (n h : ℕ) (T : Tree) : Prop :=
  ∀ t : Tree, HasHeight t h → t.size = n → Embeds t T

/-- **Complete trees.** The complete tree of height `h` in which every internal
node has exactly `n` children: a leaf at height `0`, and `n` copies of the
complete tree of height `h` below the root otherwise. -/
public def completeTree : (n : ℕ) → (h : ℕ) → Tree
  | _, 0 => .leaf
  | n, h + 1 => .node (List.replicate n (completeTree n h))

-- Every tree with a height has at least one leaf.
theorem HasHeight.size_pos {t : Tree} {h : ℕ} (ht : HasHeight t h) : 0 < t.size := by
  induction ht with
  | leaf => simp [Tree.size]
  | node hne hall ih =>
    obtain ⟨t, ts, rfl⟩ := List.exists_cons_of_ne_nil hne
    have := ih t (by simp)
    simp only [Tree.size, List.map_cons, List.sum_cons]
    omega

-- A list of trees with at least one leaf each has at most as many trees as leaves.
private theorem length_le_sum_size {ts : List Tree} (hts : ∀ t ∈ ts, 0 < t.size) :
    ts.length ≤ (ts.map Tree.size).sum := by
  induction ts with
  | nil => simp
  | cons a ts ih =>
    have ha := hts a (by simp)
    have := ih (fun t ht => hts t (by simp [ht]))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

-- A tree of a list has at most as many leaves as the whole list.
private theorem size_le_sum_size {ts : List Tree} {t : Tree} (ht : t ∈ ts) :
    t.size ≤ (ts.map Tree.size).sum := by
  induction ts with
  | nil => simp at ht
  | cons a ts ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ht with rfl | ht
    · omega
    · have := ih ht
      omega

-- Every tree of height `h` with at most `n` leaves embeds into `completeTree n h`, for every `n`:
-- the `j`-th child of a node goes to the `j`-th copy of `completeTree n h` below the root.
theorem embeds_completeTree_of_size_le {n : ℕ} :
    ∀ {h : ℕ} {t : Tree}, HasHeight t h → t.size ≤ n → Embeds t (completeTree n h) := by
  intro h
  induction h with
  | zero =>
    intro t ht _
    cases ht
    exact Embeds.leaf
  | succ h ih =>
    intro t ht hsize
    cases ht with
    | node hne hall =>
      rename_i ts
      have hpos : ∀ t ∈ ts, 0 < t.size := fun t ht => (hall t ht).size_pos
      have hsize' : (ts.map Tree.size).sum ≤ n := by simpa [Tree.size] using hsize
      have hlen : ts.length ≤ n := Nat.le_trans (length_le_sum_size hpos) hsize'
      simp only [completeTree]
      refine Embeds.node (fun j => ⟨j.val, by simpa using Nat.lt_of_lt_of_le j.isLt hlen⟩)
        (fun a b hab => hab) (fun j => ?_)
      simp only [Fin.getElem_fin, List.getElem_replicate]
      exact ih (hall _ (List.getElem_mem _))
        (Nat.le_trans (size_le_sum_size (List.getElem_mem _)) hsize')

-- For `0 < n`, the complete tree of height `h` has height `h`.
theorem hasHeight_completeTree {n : ℕ} (hn : 0 < n) : ∀ h, HasHeight (completeTree n h) h
  | 0 => HasHeight.leaf
  | h + 1 => by
    simp only [completeTree]
    refine HasHeight.node ?_ (fun t ht => ?_)
    · simp only [ne_eq, List.replicate_eq_nil_iff]
      omega
    · rw [List.eq_of_mem_replicate ht]
      exact hasHeight_completeTree hn h

-- The complete tree of height `h` with `n` children at each internal node has `n ^ h` leaves.
theorem size_completeTree (n : ℕ) : ∀ h, (completeTree n h).size = n ^ h
  | 0 => by simp [completeTree, Tree.size]
  | h + 1 => by
    simp only [completeTree, Tree.size, List.map_replicate, List.sum_replicate_nat]
    rw [size_completeTree n h, Nat.pow_succ, Nat.mul_comm]

/-- **Complete trees are universal.** For `0 < n`, the complete tree of height
`h` in which every internal node has exactly `n` children has height `h`, is
`(n, h)`-universal, and has size `n ^ h`. The positivity hypothesis `0 < n`
follows the sources, where `n` counts vertices of a parity game; without it the
height claim fails (for `n = 0` and `h ≥ 1`, `completeTree 0 h = .node []` has no
children, hence no height `h`).
Source: N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to
Algorithms*, Cambridge University Press, 2026,
doi:10.1017/9781009500678 (numbering of arXiv:2305.10546v2, 2025),
Chapter 2 (J. Fearnley and N. Fijalkow, "Parity games"), Section 2.5
and Definition 2.2; W. Czerwiński, L. Daviaud, N. Fijalkow,
M. Jurdziński, R. Lazić and P. Parys, "Universal trees grow inside
separating automata: quasi-polynomial lower bounds for parity games",
*Proceedings of the 30th ACM-SIAM SODA*, 2019, arXiv:1807.10546v2,
Section 2. -/
public theorem complete_tree_universal {n h : ℕ} (hn : 0 < n) :
    HasHeight (completeTree n h) h ∧
      IsUniversal n h (completeTree n h) ∧
      (completeTree n h).size = n ^ h :=
  ⟨hasHeight_completeTree hn h, fun _ ht hs => embeds_completeTree_of_size_le ht (Nat.le_of_eq hs),
    size_completeTree n h⟩

end Cslib.UniversalTreeWanted
