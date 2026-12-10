/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Order.Lattice.Nat
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Leaf depth metaconcept

`WantedExt.Biology.LeafDepthMetaconceptWanted.leafDepth` measures distance from the root.
`WantedExt.Biology.LeafDepthMetaconceptWanted.leafDepthSequence` sorts leaf depths
with multiplicity.
`WantedExt.Biology.LeafDepthMetaconceptWanted.leafDepthMetaconcept` sums an arbitrary real-valued
function of these depths.

## Main results

* `WantedExt.Biology.LeafDepthMetaconceptWanted.leafDepthMetaconcept_spec` proves the sequence,
  sum, isomorphism invariance, and single-leaf and multiple-leaf assertions for finite rooted trees
  with no vertex having exactly one child.

Source: M. Fischer, T. N. Hamann and K. Wicke, "Metaconcepts of rooted tree balance",
Bulletin of Mathematical Biology 87(9) (2025), 134, Section 2.1 (pp. 3–8),
Proposition 3.36 (p. 45), https://doi.org/10.1007/s11538-025-01509-y.
-/

@[expose] public section

namespace WantedExt.Biology.LeafDepthMetaconceptWanted

open scoped BigOperators NNReal

/-- The least number of edges in a directed path from the root to a vertex.
In a rooted tree, the root-to-vertex path exists and is unique. -/
noncomputable def leafDepth {V : Type*} (G : Digraph V) (r x : V) : ℕ :=
  sInf {d | ∃ p : List V, p ∈ G.paths ∧ p.head? = some r ∧
    p.getLast? = some x ∧ p.length = d + 1}

/-- The ascending list of all leaf depths, retaining repeated depths. -/
noncomputable def leafDepthSequence {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (r : V) : List ℕ :=
  (G.leaves.val.map (leafDepth G r)).sort (· ≤ ·)

/-- **First-order leaf depth metaconcept.**
The first-order leaf depth metaconcept of `G` rooted at `r`: the sum, over all leaves `x` of
`G`, of `f` evaluated at the depth of `x` from `r` (`f : ℝ≥0 → ℝ`). -/
noncomputable def leafDepthMetaconcept {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (r : V) (f : ℝ≥0 → ℝ) : ℝ :=
  ∑ x ∈ G.leaves, f (leafDepth G r x : ℝ≥0)

private theorem depth_witness {V : Type*} [Finite V] (G : Digraph V) (r x : V)
    (h : G.IsRootedTree r) :
    ∃ d, ∃ p : List V, p ∈ G.paths ∧ p.head? = some r ∧
      p.getLast? = some x ∧ p.length = d + 1 := by
  obtain ⟨l, hc, hl⟩ := List.exists_isChain_cons_of_relationReflTransGen (h.2.2.2 x)
  refine ⟨l.length, r :: l, ⟨hc, h.1.nodup_of_isChain hc⟩, rfl, ?_, rfl⟩
  rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hl]

private theorem depth_zero {V : Type*} [Finite V] (G : Digraph V) (r x : V)
    (h : G.IsRootedTree r) : leafDepth G r x = 0 ↔ x = r := by
  constructor
  · intro hz
    obtain ⟨p, _, hp, hx, hlen⟩ := Nat.sInf_mem (s := {d | ∃ p : List V,
      p ∈ G.paths ∧ p.head? = some r ∧
      p.getLast? = some x ∧ p.length = d + 1}) (depth_witness G r x h)
    change p.length = leafDepth G r x + 1 at hlen
    rw [hz] at hlen
    cases p with
    | nil => simp at hlen
    | cons a p =>
        cases p with
        | nil =>
            simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hp hx
            exact hx.symm.trans hp
        | cons b p => simp only [List.length_cons] at hlen; omega
  · intro hx
    subst x
    unfold leafDepth
    apply Nat.eq_zero_of_le_zero
    exact Nat.sInf_le ⟨[r], ⟨by simp [Digraph.paths], rfl, rfl, rfl⟩⟩

private theorem path_transport {V W : Type*} (G : Digraph V) (H : Digraph W)
    (e : V ≃ W) (ha : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) (r x : V) (d : ℕ)
    (h : ∃ p : List V, p ∈ G.paths ∧ p.head? = some r ∧
      p.getLast? = some x ∧ p.length = d + 1) :
    ∃ p : List W, p ∈ H.paths ∧ p.head? = some (e r) ∧
      p.getLast? = some (e x) ∧ p.length = d + 1 := by
  obtain ⟨p, hp, hr, hx, hd⟩ := h
  refine ⟨p.map e, ⟨?_, hp.2.map e.injective⟩, ?_, ?_, ?_⟩
  · exact (List.isChain_map e).mpr (hp.1.imp fun u v huv => (ha u v).mp huv)
  · simp [List.head?_map, hr]
  · simp [List.getLast?_map, hx]
  · simpa using hd

private theorem depth_transport {V W : Type*} (G : Digraph V) (H : Digraph W)
    (e : V ≃ W) (ha : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) (r x : V) :
    leafDepth G r x = leafDepth H (e r) (e x) := by
  unfold leafDepth
  congr 1
  ext d
  constructor
  · exact path_transport G H e ha r x d
  · intro hd
    have hb : ∀ u v, H.Adj u v ↔ G.Adj (e.symm u) (e.symm v) := by
      intro u v
      simpa using (ha (e.symm u) (e.symm v)).symm
    simpa using path_transport H G e.symm hb (e r) (e x) d hd

private theorem leaf_transport {V W : Type*} [Fintype V] [Fintype W]
    (G : Digraph V) [DecidableRel G.Adj] (H : Digraph W) [DecidableRel H.Adj]
    (e : V ≃ W) (ha : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) (x : V) :
    x ∈ G.leaves ↔ e x ∈ H.leaves := by
  simp only [Digraph.mem_leaves]
  constructor
  · intro hx w hw
    exact hx (e.symm w) ((ha x (e.symm w)).mpr (by simpa using hw))
  · intro hx w hw
    exact hx (e w) ((ha x w).mp hw)

private theorem statistics_transport {V W : Type*} [Fintype V] [Fintype W]
    (G : Digraph V) [DecidableRel G.Adj] (H : Digraph W) [DecidableRel H.Adj]
    (e : V ≃ W) (ha : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) (r : V)
    (f : ℝ≥0 → ℝ) :
    leafDepthSequence G r = leafDepthSequence H (e r) ∧
      leafDepthMetaconcept G r f = leafDepthMetaconcept H (e r) f := by
  have hm : G.leaves.map e.toEmbedding = H.leaves := by
    ext w
    rw [Finset.mem_map_equiv]
    simpa using leaf_transport G H e ha (e.symm w)
  constructor
  · unfold leafDepthSequence
    rw [← hm]
    congr 1
    simp only [Finset.map_val, Multiset.map_map]
    congr 1
    funext x
    exact depth_transport G H e ha r x
  · unfold leafDepthMetaconcept
    exact Finset.sum_equiv e (leaf_transport G H e ha) (fun x _ => by
      rw [depth_transport G H e ha r x])

private theorem one_leaf_vertices {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (r : V) (h : G.IsRootedTree r)
    (hb : ∀ v, (Finset.univ.filter (G.Adj v)).card ≠ 1)
    (hl : G.leaves.card = 1) : ∀ x : V, x = r := by
  classical
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hl
  let out (v : V) := (Finset.univ.filter (G.Adj v)).card
  let inc (v : V) := (Finset.univ.filter (fun u => G.Adj u v)).card
  have hi (v : V) : inc v = if v = r then 0 else 1 := by
    by_cases hv : v = r
    · subst v
      simp [inc, h.2.1]
    · obtain ⟨u, hu, huniq⟩ := h.2.2.1 v hv
      have hs : Finset.univ.filter (fun u => G.Adj u v) = {u} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hw => huniq w hw, fun hw => hw ▸ hu⟩
      simp [inc, hs, hv]
  have ho (v : V) : (if v = z then 0 else 2) ≤ out v := by
    by_cases hv : v = z
    · simp [hv]
    · have hnz : out v ≠ 0 := by
        intro hv0
        have hvl : v ∈ G.leaves := Digraph.mem_leaves.mpr fun w hw => by
          have he := Finset.card_eq_zero.mp hv0
          have hm : w ∈ Finset.univ.filter (G.Adj v) := by simp [hw]
          rw [he] at hm
          exact Finset.notMem_empty w hm
        rw [hz, Finset.mem_singleton] at hvl
        exact hv hvl
      have hno := hb v
      change out v ≠ 1 at hno
      simp only [hv, ↓reduceIte]
      omega
  have count : (∑ v : V, out v) = ∑ v : V, inc v :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
  have upper : (∑ v : V, inc v) = Fintype.card V - 1 := by
    simp [hi, Finset.sum_ite, Finset.filter_ne', Finset.card_erase_of_mem]
  have lower : (Fintype.card V - 1) * 2 ≤ ∑ v : V, out v := by
    calc
      _ = ∑ v : V, if v = z then 0 else 2 := by
        simp [Finset.sum_ite, Finset.filter_ne', Finset.card_erase_of_mem]
      _ ≤ _ := Finset.sum_le_sum fun v _ => ho v
  have hcard : Fintype.card V ≤ 1 := by omega
  exact fun x => (Fintype.card_le_one_iff.mp hcard) x r

private theorem root_leaf_vertices {V : Type*} (G : Digraph V) (r : V)
    (h : G.IsRootedTree r) (hl : ∀ w, ¬ G.Adj r w) : ∀ x : V, x = r := by
  intro x
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp (h.2.2.2 x) with hx | hx
  · exact hx
  · obtain ⟨y, hy, _⟩ := Relation.TransGen.head'_iff.mp hx
    exact False.elim (hl y hy)

/-- **Leaf depth sequence and the leaf depth metaconcept on tree shapes.** For a finite rooted tree
with `n ≥ 1` leaves and no vertex with exactly one child, the leaf depth sequence is ascending, has
`n` entries with multiplicities, and the first-order leaf depth metaconcept is both the sum over
leaves and the sum over this sequence. It is unchanged by any root-preserving digraph isomorphism,
so defines a statistic on tree shapes, including its restriction to binary tree shapes. When
`n = 1`, its value is `f 0`; when `n ≥ 2`, all leaf depths are at least one.

Finite vertex types represent the finite rooted trees in the source. Depth counts
edges, and `f : ℝ≥0 → ℝ` is arbitrary, allowing negative values and the depth-zero
one-vertex tree. The binary restriction is the instance in which every vertex has
zero or two children.

Source: M. Fischer, T. N. Hamann and K. Wicke, "Metaconcepts of rooted tree balance",
Bulletin of Mathematical Biology 87(9) (2025), 134, Section 2.1 (pp. 3–8),
Proposition 3.36 (p. 45), https://doi.org/10.1007/s11538-025-01509-y. -/
public theorem leafDepthMetaconcept_spec {V W : Type*} [Fintype V] [Fintype W]
    (G : Digraph V) [DecidableRel G.Adj] (r : V) (n : ℕ)
    (hrooted : G.IsRootedTree r)
    (hbranch : ∀ v, (Finset.univ.filter (G.Adj v)).card ≠ 1)
    (hn : 1 ≤ n) (hleaves : G.leaves.card = n) (f : ℝ≥0 → ℝ) :
    (leafDepthSequence G r).Pairwise (· ≤ ·) ∧
    (leafDepthSequence G r).length = n ∧
    (↑(leafDepthSequence G r) : Multiset ℕ) = G.leaves.val.map (leafDepth G r) ∧
    leafDepthMetaconcept G r f =
      ∑ x ∈ G.leaves, f (leafDepth G r x : ℝ≥0) ∧
    leafDepthMetaconcept G r f =
      ((leafDepthSequence G r).map fun d => f (d : ℝ≥0)).sum ∧
    (∀ (H : Digraph W) [DecidableRel H.Adj] (s : W) (e : V ≃ W),
      e r = s → (∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) →
      leafDepthSequence G r = leafDepthSequence H s ∧
      leafDepthMetaconcept G r f = leafDepthMetaconcept H s f) ∧
    (n = 1 → leafDepthMetaconcept G r f = f 0) ∧
    (∀ x ∈ G.leaves, leafDepth G r x = 0 ↔ n = 1) ∧
    (2 ≤ n → ∀ x ∈ G.leaves, 1 ≤ leafDepth G r x) := by
  classical
  have hs : (↑(leafDepthSequence G r) : Multiset ℕ) =
      G.leaves.val.map (leafDepth G r) := Multiset.sort_eq _ _
  have hsum : leafDepthMetaconcept G r f =
      ((leafDepthSequence G r).map fun d => f (d : ℝ≥0)).sum := by
    unfold leafDepthMetaconcept
    rw [← Finset.sum_map_val]
    change (G.leaves.val.map ((fun d : ℕ => f (d : ℝ≥0)) ∘ leafDepth G r)).sum = _
    rw [← Multiset.map_map, ← hs]
    simp only [Multiset.map_coe, Multiset.sum_coe]
    simp only [List.pure_def, List.bind_eq_flatMap]
    rw [← List.map_eq_flatMap, List.map_map]
    rfl
  have hzero : ∀ x ∈ G.leaves, leafDepth G r x = 0 ↔ n = 1 := by
    intro x hx
    constructor
    · intro hd
      have hxr := (depth_zero G r x hrooted).mp hd
      have hr : r ∈ G.leaves := hxr ▸ hx
      have hall := root_leaf_vertices G r hrooted (Digraph.mem_leaves.mp hr)
      have he : G.leaves = {r} := by
        ext v
        simp only [Finset.mem_singleton]
        exact ⟨fun _ => hall v, fun hv => hv ▸ hr⟩
      exact Nat.le_antisymm (by simpa [he] using hleaves.symm.le) hn
    · intro hn1
      apply (depth_zero G r x hrooted).mpr
      exact one_leaf_vertices G r hrooted hbranch (hleaves.trans hn1) x
  refine ⟨Multiset.pairwise_sort _ _, ?_, hs, rfl, hsum, ?_, ?_, hzero, ?_⟩
  · simpa only [leafDepthSequence, Multiset.length_sort, Multiset.card_map, Finset.card]
      using hleaves
  · intro H _ s e he ha
    subst s
    exact statistics_transport G H e ha r f
  · intro hn1
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hleaves.trans hn1)
    have hxl : x ∈ G.leaves := by simp [hx]
    simp [leafDepthMetaconcept, hx, (hzero x hxl).mpr hn1]
  · intro hn2 x hx
    have hd := hzero x hx
    omega

end WantedExt.Biology.LeafDepthMetaconceptWanted
