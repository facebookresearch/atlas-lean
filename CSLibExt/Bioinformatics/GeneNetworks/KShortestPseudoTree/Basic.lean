/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Data.List.IsChainFromTo
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.List
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The pseudo tree of single-source k-shortest simple paths

Shih and Parthasarathy (2012, §4.2) store the top-$k$ shortest simple paths from a source $s$ to
every other vertex of a directed graph with nonnegative edge lengths in a *pseudo tree*: the
shortest-path tree, into which the 2nd to $k$-th shortest paths are merged along their longest
common prefixes. The tree nodes other than the root are classified by their root-to-node path (their
*tree-path*): such a node is a *path node* if its tree-path is a top-$k$ path to its graph vertex,
and a *dummy node* otherwise. The root is neither a path node nor a dummy node.

Paths are lists of vertices, and the pseudo tree is a trie: a finite set of vertex lists that
contains the root path `[s]` and the nonempty prefixes of every top-$k$ path, so that its tree
nodes are its elements and the tree-path of a node is the node itself.

The top-$k$ paths to a vertex `a` are the simple paths from `s` to `a` that have fewer than `k`
strictly shorter simple paths from `s` to `a`. When distinct simple paths to the same vertex have
distinct lengths, these are the `k` shortest ones, or all of them if there are fewer
(`card_topPaths`, `pathLength_lt_of_mem_topPaths`).

## Main results

* `mem_mergePath_sdiff`: merging a path into a set of paths that is closed under nonempty
  prefixes adds exactly its prefixes that are longer than every prefix of it already present (its
  longest common prefix with the set is shared), and `pseudoTree_eq_foldl_mergePath` builds the
  pseudo tree for `k ≥ 1` from the one for `k = 1` by merging the other top-$k$ paths in any order.
* `exists_mem_drop_or_exists_prefix_mem_topPaths_of_isDummyNode`: the dummy-node structure
  (Theorem 1 of the source), with no assumption on the lengths.
* `ncard_isPathNode`: when distinct simple paths to the same vertex have distinct lengths and every
  vertex other than `s` has at least `k` simple paths from `s`, there are exactly $(n-1)k$ path
  nodes (from the proof of Theorem 2 of the source).
* `card_pseudoTree_le`: when distinct simple paths to the same vertex have distinct lengths and
  `k ≥ 1`, there are at most $n^2 k$ nodes (Theorem 2 of the source).
* `pseudoTree_one`: with nonnegative edge lengths and distinct lengths for distinct simple paths to
  the same vertex, the tree-paths of the pseudo tree for `k = 1` are shortest simple paths, one for
  each vertex reachable from `s`.

## References

* Y.-K. Shih and S. Parthasarathy, "A single source k-shortest paths algorithm to infer regulatory
  pathways in a gene network", *Bioinformatics* 28 (2012), i49–i58, §4.2.
-/

@[expose] public section

namespace Cslib.Bioinformatics.GeneNetworks.KShortestPseudoTree

variable {V : Type*}

/-- **Length of a path in the k-shortest-paths model.** Let $d$ be a real length on ordered pairs
of vertices. The length of a path given as a list of vertices $v_0, \dots, v_m$ is the sum
$\sum_{i < m} d(v_i, v_{i+1})$ of the lengths of its consecutive pairs of vertices; a list with at
most one vertex has length $0$.

Source: Y.-K. Shih and S. Parthasarathy, "A single source k-shortest paths algorithm to infer
regulatory pathways in a gene network", *Bioinformatics* 28 (2012), i49–i58, §4.2, where the
distance of a path followed by an edge is the sum of their distances. -/
def pathLength (d : V → V → ℝ) : List V → ℝ
  | u :: v :: rest => d u v + pathLength d (v :: rest)
  | _ => 0

/-- **Simple path from a source in the k-shortest-paths model.** Let $G$ be a digraph and $s, a$
vertices. A list of vertices is a simple path from $s$ to $a$ in $G$ when it is a chain from $s$
to $a$ in the adjacency relation of $G$ (a nonempty list that starts at $s$, ends at $a$ and joins
consecutive vertices by edges of $G$, CSLib's `List.IsChainFromTo`) and repeats no vertex.

Source: Y.-K. Shih and S. Parthasarathy, "A single source k-shortest paths algorithm to infer
regulatory pathways in a gene network", *Bioinformatics* 28 (2012), i49–i58, §4.2, where the
top-$k$ shortest paths are simple paths, in which no node appears twice. -/
def IsSimplePath (G : Digraph V) (s a : V) (p : List V) : Prop :=
  p.IsChainFromTo G.Adj s a ∧ p.Nodup

-- The nonempty prefixes of a list.
def prefixes [DecidableEq V] (p : List V) : Finset (List V) :=
  p.inits.tail.toFinset

-- Merging a path into a trie: the trie together with the nonempty prefixes of the path.
def mergePath [DecidableEq V] (T : Finset (List V)) (p : List V) : Finset (List V) :=
  T ∪ prefixes p

/-! ### Path lengths -/

section PathLength

variable (d : V → V → ℝ)

@[simp] theorem pathLength_nil : pathLength d ([] : List V) = 0 := rfl

@[simp] theorem pathLength_singleton (u : V) : pathLength d [u] = 0 := rfl

@[simp] theorem pathLength_cons_cons (u v : V) (l : List V) :
    pathLength d (u :: v :: l) = d u v + pathLength d (v :: l) := rfl

theorem pathLength_append_cons (l₁ : List V) (b : V) (l₂ : List V) :
    pathLength d (l₁ ++ b :: l₂) = pathLength d (l₁ ++ [b]) + pathLength d (b :: l₂) := by
  induction l₁ with
  | nil => simp
  | cons u t ih =>
    cases t with
    | nil => simp
    | cons w t' =>
      simp only [List.cons_append] at ih ⊢
      rw [pathLength_cons_cons, pathLength_cons_cons, ih, add_assoc]

theorem pathLength_eq_take_add_drop (P : List V) {i : ℕ} (hi : i < P.length) :
    pathLength d P = pathLength d (P.take (i + 1)) + pathLength d (P.drop i) := by
  have h1 : P.drop i = P[i] :: P.drop (i + 1) := List.drop_eq_getElem_cons hi
  have h2 : P.take (i + 1) = P.take i ++ [P[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]
    rfl
  conv_lhs => rw [← List.take_append_drop i P, h1]
  rw [pathLength_append_cons, h2, h1]

variable {d}

theorem pathLength_nonneg {G : Digraph V} (hd : ∀ u v, G.Adj u v → 0 ≤ d u v) :
    ∀ {p : List V}, p.IsChain G.Adj → 0 ≤ pathLength d p
  | [], _ => le_rfl
  | [_], _ => le_rfl
  | u :: v :: l, h => by
    rw [List.isChain_cons_cons] at h
    rw [pathLength_cons_cons]
    exact add_nonneg (hd u v h.1) (pathLength_nonneg hd h.2)

theorem pathLength_take_le {G : Digraph V} (hd : ∀ u v, G.Adj u v → 0 ≤ d u v) {P : List V}
    (hP : P.IsChain G.Adj) {i : ℕ} (hi : i < P.length) :
    pathLength d (P.take (i + 1)) ≤ pathLength d P := by
  rw [pathLength_eq_take_add_drop d P hi]
  exact le_add_of_nonneg_right (pathLength_nonneg hd (hP.drop i))

theorem pathLength_drop_le {G : Digraph V} (hd : ∀ u v, G.Adj u v → 0 ≤ d u v) {P : List V}
    (hP : P.IsChain G.Adj) {i : ℕ} (hi : i < P.length) :
    pathLength d (P.drop i) ≤ pathLength d P := by
  rw [pathLength_eq_take_add_drop d P hi]
  exact le_add_of_nonneg_left (pathLength_nonneg hd (hP.take (i + 1)))

end PathLength

/-! ### Simple paths -/

section SimplePath

variable {G : Digraph V} {s a : V}

theorem isSimplePath_iff {p : List V} : IsSimplePath G s a p ↔
    p.head? = some s ∧ p.getLast? = some a ∧ p.IsChain G.Adj ∧ p.Nodup := by
  constructor
  · rintro ⟨hc, hnd⟩
    refine ⟨?_, ?_, hc.isChain, hnd⟩
    · rw [List.head?_eq_some_head hc.ne_nil, hc.head_eq]
    · rw [List.getLast?_eq_some_getLast hc.ne_nil, hc.getLast_eq]
  · rintro ⟨h1, h2, h3, h4⟩
    have hne : p ≠ [] := by
      rintro rfl
      simp at h1
    refine ⟨⟨h3, hne, ?_, ?_⟩, h4⟩
    · exact Option.some_injective _ ((List.head?_eq_some_head hne).symm.trans h1)
    · exact Option.some_injective _ ((List.getLast?_eq_some_getLast hne).symm.trans h2)

theorem IsSimplePath.head?_eq {p : List V} (h : IsSimplePath G s a p) : p.head? = some s :=
  (isSimplePath_iff.mp h).1

theorem IsSimplePath.getLast?_eq_some {p : List V} (h : IsSimplePath G s a p) :
    p.getLast? = some a :=
  (isSimplePath_iff.mp h).2.1

theorem IsSimplePath.isChain {p : List V} (h : IsSimplePath G s a p) : p.IsChain G.Adj :=
  h.1.isChain

theorem IsSimplePath.nodup {p : List V} (h : IsSimplePath G s a p) : p.Nodup :=
  h.2

theorem IsSimplePath.ne_nil {p : List V} (h : IsSimplePath G s a p) : p ≠ [] :=
  h.1.ne_nil

theorem IsSimplePath.take {P : List V} (h : IsSimplePath G s a P) {i : ℕ} (hi : i < P.length) :
    IsSimplePath G s P[i] (P.take (i + 1)) :=
  ⟨h.1.take hi, h.2.sublist (List.take_sublist _ _)⟩

theorem IsSimplePath.eq_singleton {p : List V} (h : IsSimplePath G s s p) : p = [s] := by
  obtain ⟨h1, h2, -, h4⟩ := isSimplePath_iff.mp h
  obtain ⟨t, rfl⟩ : ∃ t, p = s :: t := by
    cases p with
    | nil => simp at h1
    | cons u t =>
      have hu : u = s := Option.some.inj h1
      exact ⟨t, by rw [hu]⟩
  cases t with
  | nil => rfl
  | cons w t =>
    exfalso
    have hmem : s ∈ w :: t := by
      rw [List.getLast?_cons_cons] at h2
      exact List.mem_of_getLast? h2
    exact (List.nodup_cons.mp h4).1 hmem

theorem isSimplePath_singleton : IsSimplePath G s s [s] :=
  ⟨List.isChainFromTo_singleton, List.nodup_singleton s⟩

theorem IsSimplePath.getLast?_eq {p : List V} {b : V} (h : IsSimplePath G s a p)
    (hb : p.getLast? = some b) : b = a := by
  rw [h.getLast?_eq_some] at hb
  exact (Option.some_injective _ hb).symm

end SimplePath


variable [Fintype V]

open Classical in
/-- **Finite set of simple paths in the k-shortest-paths model.** Let $G$ be a digraph on a finite
vertex type and $s, a$ vertices. This is the finite set of all simple paths from $s$ to $a$ in
$G$: the lists of distinct vertices that start at $s$, end at $a$ and join consecutive vertices by
edges of $G$.

Source: Y.-K. Shih and S. Parthasarathy, "A single source k-shortest paths algorithm to infer
regulatory pathways in a gene network", *Bioinformatics* 28 (2012), i49–i58, §4.2, where the
$k$-shortest paths from the starting node to a node are chosen among its simple paths. -/
noncomputable def simplePaths (G : Digraph V) (s a : V) : Finset (List V) :=
  ((Finset.univ : Finset {l : List V // l.Nodup}).map (Function.Embedding.subtype _)).filter
    (IsSimplePath G s a)

open Classical in
-- The simple paths from `s` to `a` that are strictly shorter than `p`.
noncomputable def shorterPaths (G : Digraph V) (d : V → V → ℝ) (s a : V) (p : List V) :
    Finset (List V) :=
  (simplePaths G s a).filter fun q => pathLength d q < pathLength d p

/-- **Top-k shortest simple paths from a source.** Let $G$ be a digraph on a finite vertex type,
$d$ a length on ordered pairs of vertices, $s$ a source vertex, $k$ a natural number and $a$ a
vertex. A path is a list of vertices, its length is the sum of $d(u, v)$ over its consecutive
vertices $u, v$, and a simple path from $s$ to $a$ is a list of distinct vertices that starts at
$s$, ends at $a$ and joins consecutive vertices by edges of $G$. The top-$k$ shortest paths to $a$
are the simple paths from $s$ to $a$ that have fewer than $k$ simple paths from $s$ to $a$ of
strictly smaller length.

Source: Y.-K. Shih and S. Parthasarathy, "A single source k-shortest paths algorithm to infer
regulatory pathways in a gene network", *Bioinformatics* 28 (2012), i49–i58, §4.2, where the top-$k$
paths are the $k$ shortest ones; the form by strictly shorter paths, which keeps ties, is not the
source's. -/
noncomputable def topPaths (G : Digraph V) (d : V → V → ℝ) (s : V) (k : ℕ) (a : V) :
    Finset (List V) :=
  (simplePaths G s a).filter fun p => (shorterPaths G d s a p).card < k

/-! ### The finite sets of simple, shorter and top-k paths -/

section TopPaths

variable {G : Digraph V} {d : V → V → ℝ} {s a : V} {k : ℕ}

theorem mem_simplePaths {p : List V} : p ∈ simplePaths G s a ↔ IsSimplePath G s a p := by
  unfold simplePaths
  simp only [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.subtype_apply, true_and]
    exact ⟨⟨p, h.nodup⟩, rfl⟩

theorem mem_shorterPaths {p q : List V} :
    q ∈ shorterPaths G d s a p ↔ q ∈ simplePaths G s a ∧ pathLength d q < pathLength d p := by
  unfold shorterPaths
  simp only [Finset.mem_filter]

theorem mem_topPaths {p : List V} :
    p ∈ topPaths G d s k a ↔ p ∈ simplePaths G s a ∧ (shorterPaths G d s a p).card < k := by
  unfold topPaths
  simp only [Finset.mem_filter]

theorem topPaths_subset_simplePaths : topPaths G d s k a ⊆ simplePaths G s a :=
  fun _ hp => (mem_topPaths.mp hp).1

theorem topPaths_mono {k' : ℕ} (h : k ≤ k') : topPaths G d s k a ⊆ topPaths G d s k' a := by
  intro p hp
  rw [mem_topPaths] at hp ⊢
  exact ⟨hp.1, hp.2.trans_le h⟩

theorem shorterPaths_subset {p p' : List V} (h : pathLength d p ≤ pathLength d p') :
    shorterPaths G d s a p ⊆ shorterPaths G d s a p' := by
  intro q hq
  rw [mem_shorterPaths] at hq ⊢
  exact ⟨hq.1, hq.2.trans_le h⟩

-- A top-`k` path is strictly shorter than any simple path to the same vertex that is not one.
theorem pathLength_lt_of_mem_topPaths {p q : List V} (hq : q ∈ topPaths G d s k a)
    (hp : p ∈ simplePaths G s a) (hp' : p ∉ topPaths G d s k a) :
    pathLength d q < pathLength d p := by
  by_contra h
  push Not at h
  have hcard := Finset.card_le_card (shorterPaths_subset (G := G) (s := s) (a := a) h)
  rw [mem_topPaths] at hq hp'
  push Not at hp'
  exact absurd (hp' hp) (not_le.mpr (hcard.trans_lt hq.2))

theorem mem_topPaths_of_pathLength_le {p r : List V} (hr : r ∈ simplePaths G s a)
    (hp : p ∈ topPaths G d s k a) (h : pathLength d r ≤ pathLength d p) :
    r ∈ topPaths G d s k a := by
  rw [mem_topPaths] at hp ⊢
  exact ⟨hr, (Finset.card_le_card (shorterPaths_subset h)).trans_lt hp.2⟩

theorem self_notMem_shorterPaths (p : List V) : p ∉ shorterPaths G d s a p := by
  simp [mem_shorterPaths]

theorem card_shorterPaths_lt {p : List V} (hp : p ∈ simplePaths G s a) :
    (shorterPaths G d s a p).card < (simplePaths G s a).card := by
  refine Finset.card_lt_card ⟨fun q hq => (mem_shorterPaths.mp hq).1, fun h => ?_⟩
  exact self_notMem_shorterPaths p (h hp)

-- When distinct simple paths to `a` have distinct lengths, the number of top-`k` paths to `a` is
-- `k`, or the number of simple paths to `a` if there are fewer.
theorem card_topPaths (hinj : Set.InjOn (pathLength d) (simplePaths G s a)) :
    (topPaths G d s k a).card = min k (simplePaths G s a).card := by
  classical
  set S := simplePaths G s a
  set rank : List V → ℕ := fun p => (shorterPaths G d s a p).card with hrank
  have hlt : ∀ p ∈ S, ∀ q ∈ S, pathLength d p < pathLength d q → rank p < rank q := by
    intro p hp q hq h
    refine Finset.card_lt_card ⟨shorterPaths_subset h.le, fun hsub => ?_⟩
    exact self_notMem_shorterPaths p (hsub (mem_shorterPaths.mpr ⟨hp, h⟩))
  have hinjr : Set.InjOn rank S := by
    intro p hp q hq h
    by_contra hne
    have hne' : pathLength d p ≠ pathLength d q := fun h' => hne (hinj hp hq h')
    rcases lt_or_gt_of_ne hne' with h' | h'
    · exact (hlt p hp q hq h').ne h
    · exact (hlt q hq p hp h').ne h.symm
  have himage : S.image rank = Finset.range S.card := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (card_shorterPaths_lt hp)
    · rw [Finset.card_range, Finset.card_image_of_injOn hinjr]
  have htop : topPaths G d s k a = S.filter fun p => rank p < k := rfl
  have himage' : (S.filter fun p => rank p < k).image rank =
      (Finset.range S.card).filter (· < k) := by
    rw [← himage]
    ext x
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨p, ⟨hp, hpk⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, hpk⟩
    · rintro ⟨⟨p, hp, rfl⟩, hpk⟩
      exact ⟨p, ⟨hp, hpk⟩, rfl⟩
  have hrange : (Finset.range S.card).filter (· < k) = Finset.range (min k S.card) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [htop, ← Finset.card_image_of_injOn (hinjr.mono (Finset.filter_subset _ _)), himage',
    hrange, Finset.card_range]

theorem card_topPaths_le (hinj : Set.InjOn (pathLength d) (simplePaths G s a)) :
    (topPaths G d s k a).card ≤ k :=
  (card_topPaths hinj).trans_le (min_le_left _ _)

theorem topPaths_disjoint {b : V} (hab : a ≠ b) :
    Disjoint (topPaths G d s k a) (topPaths G d s k b) := by
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have ha := mem_simplePaths.mp (topPaths_subset_simplePaths hpa)
  have hb := mem_simplePaths.mp (topPaths_subset_simplePaths hpb)
  exact hab (hb.getLast?_eq ha.getLast?_eq_some)

end TopPaths

variable [DecidableEq V]

/-- **Pseudo tree as a trie of the top-k shortest simple paths.** Let $G$ be a digraph on a
finite vertex type, $d$ a length on ordered pairs of vertices, $s$ a source vertex and $k$ a
natural number. The pseudo tree is the trie of all top-$k$ shortest simple paths from $s$ to the
vertices other than $s$: the set of lists of vertices consisting of the root path $[s]$ and every
nonempty prefix of a top-$k$ shortest path from $s$ to a vertex $a \ne s$. Its elements are its
tree nodes, each its own tree-path, and the graph vertex of a tree node is the last vertex of its
tree-path.

Source: Y.-K. Shih and S. Parthasarathy, "A single source k-shortest paths algorithm to infer
regulatory pathways in a gene network", *Bioinformatics* 28 (2012), i49–i58, §4.2,
Definitions 1 and 2. -/
noncomputable def pseudoTree (G : Digraph V) (d : V → V → ℝ) (s : V) (k : ℕ) : Finset (List V) :=
  insert [s] ((Finset.univ.erase s).biUnion fun a => (topPaths G d s k a).biUnion prefixes)

/-- **Path nodes of a k-shortest-paths pseudo tree.** Let $G$ be a digraph on a finite vertex
type, $d$ a length on ordered pairs of vertices, $s$ a source vertex and $k$ a natural number. A
path node of the pseudo tree is a tree node $p$ other than the root $[s]$ whose tree-path $p$ is a
top-$k$ shortest simple path from $s$ to its last vertex.

Source: Y.-K. Shih and S. Parthasarathy, "A single source k-shortest paths algorithm to infer
regulatory pathways in a gene network", *Bioinformatics* 28 (2012), i49–i58, §4.2,
Definition 3. -/
def IsPathNode (G : Digraph V) (d : V → V → ℝ) (s : V) (k : ℕ) (p : List V) : Prop :=
  p ∈ pseudoTree G d s k ∧ p ≠ [s] ∧ ∃ a, p.getLast? = some a ∧ p ∈ topPaths G d s k a

/-- **Dummy nodes of a k-shortest-paths pseudo tree.** Let $G$ be a digraph on a finite vertex
type, $d$ a length on ordered pairs of vertices, $s$ a source vertex and $k$ a natural number. A
dummy node of the pseudo tree is a tree node $p$ other than the root $[s]$ whose tree-path $p$ is
not a top-$k$ shortest simple path from $s$ to its last vertex.

Source: Y.-K. Shih and S. Parthasarathy, "A single source k-shortest paths algorithm to infer
regulatory pathways in a gene network", *Bioinformatics* 28 (2012), i49–i58, §4.2,
Definition 3. -/
def IsDummyNode (G : Digraph V) (d : V → V → ℝ) (s : V) (k : ℕ) (p : List V) : Prop :=
  p ∈ pseudoTree G d s k ∧ p ≠ [s] ∧ ∃ a, p.getLast? = some a ∧ p ∉ topPaths G d s k a

/-! ### The pseudo tree as a trie -/

section PseudoTree

variable {G : Digraph V} {d : V → V → ℝ} {s : V} {k : ℕ}

omit [Fintype V] in
theorem mem_prefixes {p q : List V} : q ∈ prefixes p ↔ q ≠ [] ∧ q <+: p := by
  unfold prefixes
  rw [List.mem_toFinset]
  cases p with
  | nil => simp
  | cons u t =>
    simp only [List.inits_cons, List.tail_cons, List.mem_map, List.mem_inits]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨List.cons_ne_nil _ _, (List.prefix_cons_inj u).mpr hr⟩
    · rintro ⟨hq, hpre⟩
      cases q with
      | nil => exact absurd rfl hq
      | cons w r =>
        obtain ⟨rfl, hr⟩ : w = u ∧ r <+: t := List.cons_prefix_cons.mp hpre
        exact ⟨r, hr, rfl⟩

theorem mem_pseudoTree {q : List V} :
    q ∈ pseudoTree G d s k ↔ q = [s] ∨ ∃ a, a ≠ s ∧ ∃ p ∈ topPaths G d s k a, q ≠ [] ∧ q <+: p := by
  simp [pseudoTree, mem_prefixes]

theorem singleton_mem_pseudoTree : [s] ∈ pseudoTree G d s k :=
  mem_pseudoTree.mpr (Or.inl rfl)

theorem mem_pseudoTree_of_mem_topPaths {a : V} (ha : a ≠ s) {p : List V}
    (hp : p ∈ topPaths G d s k a) : p ∈ pseudoTree G d s k :=
  mem_pseudoTree.mpr <| Or.inr ⟨a, ha, p, hp,
    (mem_simplePaths.mp (topPaths_subset_simplePaths hp)).ne_nil, List.prefix_refl p⟩

-- The pseudo tree is closed under nonempty prefixes: it is a trie rooted at `[s]`.
theorem mem_pseudoTree_of_prefix {q r : List V} (hq : q ∈ pseudoTree G d s k) (hr : r ≠ [])
    (hrq : r <+: q) : r ∈ pseudoTree G d s k := by
  rcases mem_pseudoTree.mp hq with rfl | ⟨a, ha, p, hp, -, hqp⟩
  · obtain ⟨t, ht⟩ := hrq
    cases r with
    | nil => exact absurd rfl hr
    | cons u r =>
      cases r with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
        rw [ht.1]
        exact singleton_mem_pseudoTree
      | cons w r => simp at ht
  · exact mem_pseudoTree.mpr (Or.inr ⟨a, ha, p, hp, hr, hrq.trans hqp⟩)

theorem pseudoTree_mono {k' : ℕ} (h : k ≤ k') : pseudoTree G d s k ⊆ pseudoTree G d s k' := by
  intro q hq
  rcases mem_pseudoTree.mp hq with rfl | ⟨a, ha, p, hp, hq0, hqp⟩
  · exact singleton_mem_pseudoTree
  · exact mem_pseudoTree.mpr (Or.inr ⟨a, ha, p, topPaths_mono h hp, hq0, hqp⟩)

omit [Fintype V] in
-- Merging a path `p` into a set of paths `T` that is closed under nonempty prefixes adds exactly
-- the prefixes of `p` that are longer than every prefix of `p` already in `T`: the longest common
-- prefix of `p` with `T` is shared, and the rest of `p` is attached below it.
theorem mem_mergePath_sdiff {T : Finset (List V)}
    (hT : ∀ q ∈ T, ∀ r, r ≠ [] → r <+: q → r ∈ T) {p q : List V} :
    q ∈ mergePath T p \ T ↔ q ≠ [] ∧ q <+: p ∧ ∀ r ∈ T, r <+: p → r.length < q.length := by
  simp only [mergePath, Finset.mem_sdiff, Finset.mem_union, mem_prefixes]
  constructor
  · rintro ⟨h | ⟨hq, hqp⟩, hqT⟩
    · exact absurd h hqT
    refine ⟨hq, hqp, fun r hr hrp => ?_⟩
    by_contra hlen
    exact hqT (hT r hr q hq (List.prefix_of_prefix_length_le hqp hrp (not_lt.mp hlen)))
  · rintro ⟨hq, hqp, hlong⟩
    exact ⟨Or.inr ⟨hq, hqp⟩, fun hqT => lt_irrefl _ (hlong q hqT hqp)⟩

omit [Fintype V] in
theorem foldl_mergePath (T : Finset (List V)) (L : List (List V)) :
    L.foldl mergePath T = T ∪ L.toFinset.biUnion prefixes := by
  induction L generalizing T with
  | nil => simp
  | cons p L ih =>
    rw [List.foldl_cons, ih, List.toFinset_cons, Finset.biUnion_insert, mergePath,
      Finset.union_assoc]

/-- **Building the k-shortest-paths pseudo tree by merging paths.** Let $G$ be a digraph on a
finite vertex type, $d$ a length on ordered pairs of vertices, $s$ a source vertex and $k \ge 1$
a natural number. Let $L$ be a list of paths whose members are exactly the top-$k$ shortest simple
paths from $s$ to the vertices $a \ne s$ that are not top-$1$ shortest simple paths to $a$, in any
order and possibly repeated, and let merging a path into a set of paths add the nonempty prefixes
of the path to the set. Then merging the paths of $L$ one after the other into the pseudo tree for
$k = 1$ gives the pseudo tree for $k$.

Source: Y.-K. Shih and S. Parthasarathy, "A single source k-shortest paths algorithm to infer
regulatory pathways in a gene network", *Bioinformatics* 28 (2012), i49–i58, §4.2, Definition 1:
for $k = 1$ the pseudo tree is the shortest-path tree, and for $k > 1$ the 2nd to $k$-th shortest
paths are iteratively merged into it by sharing their longest common prefixes. -/
theorem pseudoTree_eq_foldl_mergePath (hk : 1 ≤ k) (L : List (List V))
    (hL : ∀ p, p ∈ L ↔ ∃ a, a ≠ s ∧ p ∈ topPaths G d s k a ∧ p ∉ topPaths G d s 1 a) :
    pseudoTree G d s k = L.foldl mergePath (pseudoTree G d s 1) := by
  rw [foldl_mergePath]
  ext q
  simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset, mem_prefixes]
  constructor
  · intro hq
    rcases mem_pseudoTree.mp hq with rfl | ⟨a, ha, p, hp, hq0, hqp⟩
    · exact Or.inl singleton_mem_pseudoTree
    · by_cases hp1 : p ∈ topPaths G d s 1 a
      · exact Or.inl (mem_pseudoTree.mpr (Or.inr ⟨a, ha, p, hp1, hq0, hqp⟩))
      · exact Or.inr ⟨p, (hL p).mpr ⟨a, ha, hp, hp1⟩, hq0, hqp⟩
  · rintro (hq | ⟨p, hpL, hq0, hqp⟩)
    · exact pseudoTree_mono hk hq
    · obtain ⟨a, ha, hp, -⟩ := (hL p).mp hpL
      exact mem_pseudoTree.mpr (Or.inr ⟨a, ha, p, hp, hq0, hqp⟩)

-- Every tree node is a simple path from `s` to its last vertex.
theorem exists_isSimplePath_of_mem_pseudoTree {q : List V} (hq : q ∈ pseudoTree G d s k) :
    ∃ b, q.getLast? = some b ∧ IsSimplePath G s b q := by
  rcases mem_pseudoTree.mp hq with rfl | ⟨a, -, p, hp, hq0, hqp⟩
  · exact ⟨s, rfl, isSimplePath_singleton⟩
  · have hps := mem_simplePaths.mp (topPaths_subset_simplePaths hp)
    have hlen : q.length - 1 < p.length := by
      have := hqp.length_le
      have : 0 < q.length := List.length_pos_iff.mpr hq0
      omega
    have heq : q = p.take (q.length - 1 + 1) := by
      rw [Nat.sub_add_cancel (List.length_pos_iff.mpr hq0)]
      exact List.prefix_iff_eq_take.mp hqp
    rw [heq]
    exact ⟨_, (hps.take hlen).getLast?_eq_some, hps.take hlen⟩

end PseudoTree


/-! ### Dummy nodes -/

section Dummy

variable {G : Digraph V} {d : V → V → ℝ} {s : V} {k : ℕ}

-- **Dummy-node structure** (Shih and Parthasarathy 2012, Theorem 1). If a top-`k` path `P` to `a`
-- passes through a dummy node, the tree node `P.take (i + 1)` with graph vertex `B = P[i]`, then
-- every top-`k` path `Q` to `B` meets the suffix `P.drop i` of `P` from `B` at a vertex other than
-- `B`, or is a prefix of a top-`k` path to `a`. No assumption on ties or signs of lengths is needed
-- for the top-`k` sets as defined here.
theorem exists_mem_drop_or_exists_prefix_mem_topPaths_of_isDummyNode {a : V} {P : List V}
    (hP : P ∈ topPaths G d s k a) {i : ℕ} (hi : i < P.length)
    (hB : IsDummyNode G d s k (P.take (i + 1))) {Q : List V} (hQ : Q ∈ topPaths G d s k P[i]) :
    (∃ x ∈ Q, x ≠ P[i] ∧ x ∈ P.drop i) ∨ ∃ R ∈ topPaths G d s k a, Q <+: R := by
  by_cases hmeet : ∃ x ∈ Q, x ≠ P[i] ∧ x ∈ P.drop i
  · exact Or.inl hmeet
  right
  push Not at hmeet
  have hPs := mem_simplePaths.mp (topPaths_subset_simplePaths hP)
  have hP1s := hPs.take hi
  have hQs := mem_simplePaths.mp (topPaths_subset_simplePaths hQ)
  -- The prefix of `P` up to the dummy node is not a top-`k` path to `B`.
  have hP1 : P.take (i + 1) ∉ topPaths G d s k P[i] := by
    obtain ⟨-, -, b, hb, hbtop⟩ := hB
    rwa [hP1s.getLast?_eq hb] at hbtop
  have hlt : pathLength d Q < pathLength d (P.take (i + 1)) :=
    pathLength_lt_of_mem_topPaths hQ (mem_simplePaths.mpr hP1s) hP1
  -- The dummy node is not the last vertex of `P`.
  have hi' : i + 1 < P.length := by
    by_contra h
    have hlen : i + 1 = P.length := by omega
    have htake : P.take (i + 1) = P := by rw [hlen, List.take_length]
    have hlast : P[i] = a := by
      have := hP1s.getLast?_eq_some
      rw [htake, hPs.getLast?_eq_some] at this
      exact (Option.some_injective _ this).symm
    rw [htake, hlast] at hP1
    exact hP1 hP
  -- The vertex `B` does not occur again on `P` after position `i`.
  have hBnot : P[i] ∉ P.drop (i + 1) := by
    have hnd := hPs.nodup
    rw [← List.take_append_drop (i + 1) P, List.nodup_append] at hnd
    have hmem : P[i] ∈ P.take (i + 1) := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp only [List.length_take]; omega, by simp⟩
    exact fun h => hnd.2.2 _ hmem _ h rfl
  -- Write `Q` as its last vertex `B` appended to its other vertices.
  obtain ⟨Q', hQ'⟩ : ∃ Q', Q = Q' ++ [P[i]] := by
    refine ⟨Q.dropLast, ?_⟩
    have := List.dropLast_append_getLast? (l := Q) (a := P[i]) hQs.getLast?_eq_some
    exact this.symm
  have hdrop : P.drop i = P[i] :: P.drop (i + 1) := List.drop_eq_getElem_cons hi
  refine ⟨Q ++ P.drop (i + 1), ?_, List.prefix_append _ _⟩
  have hRs : IsSimplePath G s a (Q ++ P.drop (i + 1)) := by
    refine isSimplePath_iff.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [List.head?_append_of_ne_nil _ hQs.ne_nil]
      exact hQs.head?_eq
    · have hne : P.drop (i + 1) ≠ [] := by
        rw [Ne, List.drop_eq_nil_iff]
        omega
      rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_drop]
      split_ifs with h
      · omega
      · exact hPs.getLast?_eq_some
    · have hc1 : (Q' ++ [P[i]]).IsChain G.Adj := hQ' ▸ hQs.isChain
      have hc2 : ([P[i]] ++ P.drop (i + 1)).IsChain G.Adj := by
        rw [List.singleton_append, ← hdrop]
        exact hPs.isChain.drop i
      rw [hQ', List.append_assoc]
      have := hc1.append_overlap hc2 (List.cons_ne_nil _ _)
      rwa [List.append_assoc] at this
    · rw [List.nodup_append]
      refine ⟨hQs.nodup, hPs.nodup.sublist (List.drop_sublist _ _), ?_⟩
      intro x hxQ y hy hxy
      subst hxy
      have hxB : x ≠ P[i] := fun h => hBnot (h ▸ hy)
      exact hmeet x hxQ hxB (hdrop ▸ List.mem_cons_of_mem _ hy)
  refine mem_topPaths_of_pathLength_le (mem_simplePaths.mpr hRs) hP ?_
  have hsplitP := pathLength_eq_take_add_drop d P hi
  have hsplitR : pathLength d (Q ++ P.drop (i + 1)) = pathLength d Q + pathLength d (P.drop i) := by
    rw [hdrop, hQ', List.append_assoc, List.singleton_append, pathLength_append_cons]
  rw [hsplitR, hsplitP]
  linarith

end Dummy

/-! ### Counting the nodes -/

section Count

variable {G : Digraph V} {d : V → V → ℝ} {s : V} {k : ℕ}

theorem isPathNode_iff {p : List V} :
    IsPathNode G d s k p ↔ ∃ a, a ≠ s ∧ p ∈ topPaths G d s k a := by
  constructor
  · rintro ⟨-, hps, b, hb, hpb⟩
    refine ⟨b, fun hbs => hps ?_, hpb⟩
    subst hbs
    exact (mem_simplePaths.mp (topPaths_subset_simplePaths hpb)).eq_singleton
  · rintro ⟨a, ha, hpa⟩
    have hs := mem_simplePaths.mp (topPaths_subset_simplePaths hpa)
    refine ⟨mem_pseudoTree_of_mem_topPaths ha hpa, fun h => ha ?_, a, hs.getLast?_eq_some, hpa⟩
    have := hs.getLast?_eq_some
    rw [h] at this
    exact (Option.some_injective _ this).symm

theorem setOf_isPathNode :
    {p | IsPathNode G d s k p} = ↑((Finset.univ.erase s).biUnion (topPaths G d s k)) := by
  ext p
  simp [isPathNode_iff]

-- **Number of path nodes** (Shih and Parthasarathy 2012, proof of Theorem 2). When distinct simple
-- paths to the same vertex have distinct lengths and every vertex other than `s` has at least `k`
-- simple paths from `s`, the pseudo tree has exactly `(n - 1) * k` path nodes.
theorem ncard_isPathNode (hinj : ∀ a, Set.InjOn (pathLength d) (simplePaths G s a))
    (hk : ∀ a, a ≠ s → k ≤ (simplePaths G s a).card) :
    {p | IsPathNode G d s k p}.ncard = (Fintype.card V - 1) * k := by
  rw [setOf_isPathNode, Set.ncard_coe_finset, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (g := fun _ => k), Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]
    intro a ha
    rw [card_topPaths (hinj a), min_eq_left (hk a (Finset.ne_of_mem_erase ha))]
  · intro a _ b _ hab
    exact topPaths_disjoint hab

omit [Fintype V] in
theorem card_prefixes_le (p : List V) : (prefixes p).card ≤ p.length := by
  unfold prefixes
  refine (List.toFinset_card_le _).trans ?_
  simp

-- **Size of the pseudo tree** (Shih and Parthasarathy 2012, Theorem 2). When distinct simple paths
-- to the same vertex have distinct lengths, the pseudo tree for `k ≥ 1` has at most `n ^ 2 * k`
-- nodes.
theorem card_pseudoTree_le (hinj : ∀ a, Set.InjOn (pathLength d) (simplePaths G s a))
    (hk : 1 ≤ k) : (pseudoTree G d s k).card ≤ Fintype.card V ^ 2 * k := by
  set n := Fintype.card V
  have hn : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨s⟩
  have hpaths : ∀ a, ((topPaths G d s k a).biUnion prefixes).card ≤ k * n := by
    intro a
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ p ∈ topPaths G d s k a, (prefixes p).card
        ≤ ∑ _p ∈ topPaths G d s k a, n := by
          refine Finset.sum_le_sum fun p hp => (card_prefixes_le p).trans ?_
          exact (mem_simplePaths.mp (topPaths_subset_simplePaths hp)).nodup.length_le_card
      _ = (topPaths G d s k a).card * n := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ k * n := Nat.mul_le_mul_right _ (card_topPaths_le (hinj a))
  calc (pseudoTree G d s k).card
      ≤ ((Finset.univ.erase s).biUnion fun a => (topPaths G d s k a).biUnion prefixes).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ (∑ a ∈ Finset.univ.erase s, ((topPaths G d s k a).biUnion prefixes).card) + 1 :=
        Nat.add_le_add_right Finset.card_biUnion_le _
    _ ≤ (∑ _a ∈ Finset.univ.erase s, k * n) + 1 :=
        Nat.add_le_add_right (Finset.sum_le_sum fun a _ => hpaths a) _
    _ = (n - 1) * (k * n) + 1 := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ s),
          Finset.card_univ]
    _ ≤ n ^ 2 * k := by
        have h1 : (n - 1) * (k * n) + k * n = n ^ 2 * k := by
          obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          rw [hm, Nat.add_sub_cancel]
          ring
        have h2 : 1 ≤ k * n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        calc (n - 1) * (k * n) + 1 ≤ (n - 1) * (k * n) + k * n := Nat.add_le_add_left h2 _
          _ = n ^ 2 * k := h1

end Count


/-! ### The case `k = 1`: the shortest-path tree -/

section ShortestPathTree

variable {G : Digraph V} {d : V → V → ℝ} {s : V}

omit [DecidableEq V] in
theorem mem_topPaths_one {a : V} {p : List V} :
    p ∈ topPaths G d s 1 a ↔
      p ∈ simplePaths G s a ∧ ∀ q ∈ simplePaths G s a, pathLength d p ≤ pathLength d q := by
  rw [mem_topPaths, Nat.lt_one_iff, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_shorterPaths, not_and, not_lt]

-- With nonnegative edge lengths, every nonempty prefix of a shortest simple path is a shortest
-- simple path to its last vertex.
omit [DecidableEq V] in
theorem take_mem_topPaths_one (hd : ∀ u v, G.Adj u v → 0 ≤ d u v) {a : V} {P : List V}
    (hP : P ∈ topPaths G d s 1 a) {i : ℕ} (hi : i < P.length) :
    P.take (i + 1) ∈ topPaths G d s 1 P[i] := by
  classical
  have hPs := mem_simplePaths.mp (topPaths_subset_simplePaths hP)
  have hP1s := hPs.take hi
  rw [mem_topPaths_one]
  refine ⟨mem_simplePaths.mpr hP1s, fun Q hQ => ?_⟩
  by_contra hlt
  push Not at hlt
  have hQs := mem_simplePaths.mp hQ
  have hdrop : P.drop i = P[i] :: P.drop (i + 1) := List.drop_eq_getElem_cons hi
  -- The first vertex of `Q` that lies on the suffix `P.drop i` of `P`.
  have hlastQ : P[i] ∈ Q := List.mem_of_getLast? hQs.getLast?_eq_some
  have hex : ∃ x ∈ Q, decide (x ∈ P.drop i) = true :=
    ⟨P[i], hlastQ, by rw [decide_eq_true_eq, hdrop]; exact List.mem_cons_self ..⟩
  have hj : Q.findIdx (fun x => decide (x ∈ P.drop i)) < Q.length :=
    List.findIdx_lt_length_of_exists hex
  set j := Q.findIdx (fun x => decide (x ∈ P.drop i)) with hjdef
  have hQj : Q[j] ∈ P.drop i := by
    have := List.findIdx_getElem (w := hj)
    simpa using this
  have hbefore : ∀ x ∈ Q.take j, x ∉ P.drop i := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_take] at hm
    have hmj : m < j := lt_of_lt_of_le hm (min_le_left _ _)
    have := List.not_of_lt_findIdx hmj
    rw [List.getElem_take]
    simpa using this
  set P2 := P.drop i with hP2
  have ht : P2.idxOf Q[j] < P2.length := List.idxOf_lt_length_of_mem hQj
  set t := P2.idxOf Q[j] with htdef
  have hP2t : P2.drop t = Q[j] :: P2.drop (t + 1) := by
    rw [List.drop_eq_getElem_cons ht, List.getElem_idxOf]
  have hQtake : Q.take (j + 1) = Q.take j ++ [Q[j]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]
    rfl
  have hP2s : P2.IsChain G.Adj ∧ P2.Nodup :=
    ⟨hPs.isChain.drop i, hPs.nodup.sublist (List.drop_sublist _ _)⟩
  have hRs : IsSimplePath G s a (Q.take j ++ P2.drop t) := by
    refine isSimplePath_iff.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [hP2t, ← List.singleton_append, ← List.append_assoc, ← hQtake,
        List.head?_append_of_ne_nil]
      · simp [List.head?_take, hQs.head?_eq]
      · simp only [ne_eq, List.take_eq_nil_iff, Nat.add_one_ne_zero, false_or]
        exact hQs.ne_nil
    · rw [List.getLast?_append_of_ne_nil _ (by rw [hP2t]; exact List.cons_ne_nil _ _),
        List.getLast?_drop]
      split_ifs with h
      · omega
      · rw [hP2, List.getLast?_drop]
        split_ifs with h'
        · omega
        · exact hPs.getLast?_eq_some
    · have hc1 : (Q.take j ++ [Q[j]]).IsChain G.Adj := hQtake ▸ hQs.isChain.take (j + 1)
      have hc2 : ([Q[j]] ++ P2.drop (t + 1)).IsChain G.Adj := by
        rw [List.singleton_append, ← hP2t]
        exact hP2s.1.drop t
      rw [hP2t, ← List.singleton_append, ← List.append_assoc]
      exact hc1.append_overlap hc2 (List.cons_ne_nil _ _)
    · rw [List.nodup_append]
      refine ⟨hQs.nodup.sublist (List.take_sublist _ _),
        hP2s.2.sublist (List.drop_sublist _ _), ?_⟩
      intro x hx y hy hxy
      subst hxy
      exact hbefore x hx (List.mem_of_mem_drop hy)
  have hRlen : pathLength d (Q.take j ++ P2.drop t) ≤ pathLength d Q + pathLength d P2 := by
    rw [hP2t, pathLength_append_cons, ← hQtake, ← hP2t]
    exact add_le_add (pathLength_take_le hd hQs.isChain hj) (pathLength_drop_le hd hP2s.1 ht)
  have hsplit := pathLength_eq_take_add_drop d P hi
  have hmin := (mem_topPaths_one.mp hP).2 _ (mem_simplePaths.mpr hRs)
  rw [← hP2] at hsplit
  linarith

omit [DecidableEq V] in
theorem singleton_mem_topPaths_one : [s] ∈ topPaths G d s 1 s := by
  rw [mem_topPaths_one]
  refine ⟨mem_simplePaths.mpr isSimplePath_singleton, fun q hq => ?_⟩
  rw [(mem_simplePaths.mp hq).eq_singleton]

-- With nonnegative edge lengths, every tree node of the pseudo tree for `k = 1` is a shortest
-- simple path to its last vertex.
theorem exists_mem_topPaths_one_of_mem_pseudoTree (hd : ∀ u v, G.Adj u v → 0 ≤ d u v)
    {p : List V} (hp : p ∈ pseudoTree G d s 1) :
    ∃ b, p.getLast? = some b ∧ p ∈ topPaths G d s 1 b := by
  rcases mem_pseudoTree.mp hp with rfl | ⟨a, -, P, hP, hp0, hpP⟩
  · exact ⟨s, rfl, singleton_mem_topPaths_one⟩
  · obtain ⟨i, hi⟩ : ∃ i, p.length = i + 1 :=
      ⟨p.length - 1, by have := List.length_pos_iff.mpr hp0; omega⟩
    have hlen : i < P.length := by
      have := hpP.length_le
      omega
    have heq : p = P.take (i + 1) := by
      rw [← hi]
      exact List.prefix_iff_eq_take.mp hpP
    subst heq
    have hPs := mem_simplePaths.mp (topPaths_subset_simplePaths hP)
    exact ⟨P[i], (hPs.take hlen).getLast?_eq_some, take_mem_topPaths_one hd hP hlen⟩

-- **The pseudo tree for `k = 1` is the shortest-path tree** (Shih and Parthasarathy 2012,
-- Definition 1). With nonnegative edge lengths and distinct lengths for distinct simple paths to
-- the same vertex, every tree-path is a shortest simple path to its last vertex, distinct tree
-- nodes have distinct graph vertices, every vertex reachable from `s` has a tree node, and the tree
-- has exactly `n` nodes when every vertex is reachable from `s`.
theorem pseudoTree_one (hd : ∀ u v, G.Adj u v → 0 ≤ d u v)
    (hinj : ∀ a, Set.InjOn (pathLength d) (simplePaths G s a)) :
    (∀ p ∈ pseudoTree G d s 1, ∀ b, p.getLast? = some b →
      IsSimplePath G s b p ∧ ∀ q ∈ simplePaths G s b, pathLength d p ≤ pathLength d q) ∧
    (∀ p ∈ pseudoTree G d s 1, ∀ p' ∈ pseudoTree G d s 1, p.getLast? = p'.getLast? → p = p') ∧
    (∀ b, (simplePaths G s b).Nonempty → ∃ p ∈ pseudoTree G d s 1, p.getLast? = some b) ∧
    ((∀ b, (simplePaths G s b).Nonempty) → (pseudoTree G d s 1).card = Fintype.card V) := by
  have hshort : ∀ p ∈ pseudoTree G d s 1, ∀ b, p.getLast? = some b →
      IsSimplePath G s b p ∧ ∀ q ∈ simplePaths G s b, pathLength d p ≤ pathLength d q := by
    intro p hp b hb
    obtain ⟨b', hb', hpb'⟩ := exists_mem_topPaths_one_of_mem_pseudoTree hd hp
    rw [hb] at hb'
    cases Option.some_injective _ hb'
    exact ⟨mem_simplePaths.mp (topPaths_subset_simplePaths hpb'), (mem_topPaths_one.mp hpb').2⟩
  have huniq : ∀ p ∈ pseudoTree G d s 1, ∀ p' ∈ pseudoTree G d s 1,
      p.getLast? = p'.getLast? → p = p' := by
    intro p hp p' hp' hlast
    obtain ⟨b, hb, hpb⟩ := exists_mem_topPaths_one_of_mem_pseudoTree hd hp
    obtain ⟨b', hb', hpb'⟩ := exists_mem_topPaths_one_of_mem_pseudoTree hd hp'
    rw [hb, hb'] at hlast
    cases Option.some_injective _ hlast
    have h1 := (mem_topPaths_one.mp hpb).2 p' (topPaths_subset_simplePaths hpb')
    have h2 := (mem_topPaths_one.mp hpb').2 p (topPaths_subset_simplePaths hpb)
    exact hinj b (topPaths_subset_simplePaths hpb) (topPaths_subset_simplePaths hpb')
      (le_antisymm h1 h2)
  have hspan : ∀ b, (simplePaths G s b).Nonempty →
      ∃ p ∈ pseudoTree G d s 1, p.getLast? = some b := by
    intro b hb
    by_cases hbs : b = s
    · subst hbs
      exact ⟨[b], singleton_mem_pseudoTree, rfl⟩
    · have hcard : (topPaths G d s 1 b).card = 1 := by
        rw [card_topPaths (hinj b)]
        exact min_eq_left (Finset.card_pos.mpr hb)
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (hcard ▸ Nat.one_pos)
      exact ⟨p, mem_pseudoTree_of_mem_topPaths hbs hp,
        (mem_simplePaths.mp (topPaths_subset_simplePaths hp)).getLast?_eq_some⟩
  refine ⟨hshort, huniq, hspan, fun hall => ?_⟩
  have himage : (pseudoTree G d s 1).image List.getLast? =
      (Finset.univ : Finset V).map ⟨some, Option.some_injective _⟩ := by
    ext o
    simp only [Finset.mem_image, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨b, hb, -⟩ := exists_isSimplePath_of_mem_pseudoTree hp
      exact ⟨b, hb.symm⟩
    · rintro ⟨b, rfl⟩
      exact hspan b (hall b)
  rw [← Finset.card_image_of_injOn (fun p hp p' hp' h => huniq p hp p' hp' h), himage,
    Finset.card_map, Finset.card_univ]

end ShortestPathTree

end Cslib.Bioinformatics.GeneNetworks.KShortestPseudoTree
