/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TopologicalSort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Function.Iterate
public import MathlibExt.Combinatorics.Digraph.FiniteDAG

/-!
# Spanning arborescences and branchings

For finite directed graphs on a common vertex type, `IsBranching` describes an unrooted
branching (`none`) or a spanning out-arborescence with a specified root (`some r`). The rooted
case uses `Digraph.IsRootedTree` on the underlying digraph. Reversing both graphs gives the
in-arborescence convention; in that convention the root is a sink, and the parent-cost sum
excludes it. Graphs have at most one arc
per ordered pair: repeated entries in an adjacency list do not contribute extra arcs or costs.
A branching on a subset of vertices is represented by leaving omitted vertices isolated.

## References

* Jack Edmonds, *Optimum Branchings*, Journal of Research of the National Bureau of
  Standards, Section B 71B(4) (1967), 233–240, Sections 1–2 (definitions and arc-weight sum,
  p. 233) and Section 4 (keeping all vertices in a branching, p. 235).
* Chu Yoeng-Jin and Liu Tseng-Hong, *On the Shortest Arborescence of a Directed Graph*,
  Scientia Sinica 14(10) (1965), 1396–1400, Section I (rooted out-arborescence and arc-length
  sum, pp. 1396–1397). We also use the reversed orientation and allow weights in any additive
  commutative monoid for the sum identity.
-/

public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Arborescence

open DirectedAdjacency Function
open scoped BigOperators

variable {V : Type*} {G H : DirectedAdjacency V} {r : V}

/-- **Spanning arborescences and branchings.** Let `G` and `H` be finite directed adjacency graphs
 on the same vertex type, with arcs determined by their endpoints. Every arc of `H` must lie in `G`.
 With `root = none` (the default), require every vertex to have at most one incoming arc and `H` to
 have no directed cycle. Isolated vertices are allowed, including as placeholders for vertices
 omitted from a branching, and an empty vertex type is allowed in this case. With `root = some r`,
 require `H`'s digraph to be a `Digraph.IsRootedTree` at `r`: it is acyclic, there is no arc into
 `r`, every other vertex has exactly one incoming arc, and `r` reaches every vertex (including
 itself by a length-zero walk). That the last three conditions already imply acyclicity is proved
 separately by `Digraph.isRootedTree_iff`, not by this definition. This is the spanning
 out-arborescence case. For a vertex type with decidable equality, applying it to both transposes
 gives the spanning in-arborescence case. See Edmonds, *Optimum Branchings*, Sections 1–2, p. 233
 and Section 4, p. 235, and Chu and Liu, *On the Shortest Arborescence of a Directed Graph*,
 Section I, pp. 1396–1397. -/
def IsBranching (G H : DirectedAdjacency V) (root : Option V := none) : Prop :=
  H.toDigraph ≤ G.toDigraph ∧
    match root with
    | none => (∀ u v w, H.Edge u w → H.Edge v w → u = v) ∧ TopologicalSort.IsAcyclic H
    | some r => H.toDigraph.IsRootedTree r

private theorem toDigraph_le_iff :
    H.toDigraph ≤ G.toDigraph ↔ ∀ u v, H.Edge u v → G.Edge u v := by
  constructor
  · intro h u v edge
    exact toDigraph_adj.mp (h (toDigraph_adj.mpr edge))
  · intro h u v edge
    exact toDigraph_adj.mpr (h u v (toDigraph_adj.mp edge))

/-- **Branching criterion.** On a common finite vertex type, `H` is a branching of `G` if
 and only if every arc of `H` is in `G`, any two arcs of `H` into the same vertex have the same
 source, and `H` is acyclic. -/
theorem isBranching_none_iff :
    IsBranching G H none ↔ (∀ u v, H.Edge u v → G.Edge u v) ∧
      (∀ u v w, H.Edge u w → H.Edge v w → u = v) ∧ TopologicalSort.IsAcyclic H := by
  exact and_congr_left' toDigraph_le_iff

/-- **Spanning out-arborescences as rooted trees.** On a common finite vertex type, `H` is a
 spanning out-arborescence of `G` at `r` if and only if its digraph is a spanning subgraph of
 the digraph of `G` and is a rooted tree at `r`. -/
theorem isBranching_some_iff_isRootedTree :
    IsBranching G H (some r) ↔ H.toDigraph ≤ G.toDigraph ∧ H.toDigraph.IsRootedTree r := Iff.rfl

/-- **Spanning out-arborescence criterion.** On a common finite vertex type, `H` is a spanning
 out-arborescence of `G` rooted at `r` if and only if every arc of `H` is in `G`, `r` has no
 incoming arc, every other vertex has exactly one incoming arc, and every vertex is reachable
 from `r`, allowing the length-zero walk at `r`. -/
theorem isBranching_some_iff :
    IsBranching G H (some r) ↔ (∀ u v, H.Edge u v → G.Edge u v) ∧
      (∀ v, ¬ H.Edge v r) ∧ (∀ v, v ≠ r → ∃! u, H.Edge u v) ∧ ∀ v, H.Reachable r v := by
  have reach (v : V) : Relation.ReflTransGen H.toDigraph.Adj r v ↔ H.Reachable r v := by
    rw [reachable_iff_reflTransGen]
    exact ⟨Relation.ReflTransGen.mono (fun _ _ he => toDigraph_adj.mp he) _ _,
      Relation.ReflTransGen.mono (fun _ _ he => toDigraph_adj.mpr he) _ _⟩
  simp only [isBranching_some_iff_isRootedTree, toDigraph_le_iff, Digraph.isRootedTree_iff,
    toDigraph_adj, reach]

/-- **A spanning out-arborescence is a branching.** On a common finite vertex type, if `H` is
 a spanning out-arborescence of `G` at `r`, then `H` is a branching of `G` after forgetting the
 specified root. -/
theorem IsBranching.of_some (h : IsBranching G H (some r)) : IsBranching G H none := by
  obtain ⟨hsub, hroot, hparent, _⟩ := isBranching_some_iff.mp h
  refine isBranching_none_iff.mpr ⟨hsub, ?_, ?_⟩
  · intro u v w hu hv
    have hw : w ≠ r := fun eq => hroot u (eq ▸ hu)
    obtain ⟨p, _, unique⟩ := hparent w hw
    exact (unique u hu).trans (unique v hv).symm
  · apply (TopologicalSort.isAcyclic_iff_no_directedCycle H).mpr
    rintro ⟨cycle, hc⟩
    obtain ⟨hne, _, hchain, hclose, _⟩ :=
      (TopologicalSort.directedCycleIn_iff H H.vertices cycle).mp hc
    have hpath := Relation.ReflTransGen.mono (fun _ _ edge => toDigraph_adj.mpr edge) _ _
      (List.relationReflTransGen_of_exists_isChain cycle hchain hne)
    have htree := (isBranching_some_iff_isRootedTree.mp h).2
    exact htree.1 _ (Relation.TransGen.tail' hpath (toDigraph_adj.mpr hclose))

/-- **Spanning in-arborescence criterion.** On a common finite vertex type with decidable
 equality, the transpose of `H` is a spanning out-arborescence of the transpose of `G` rooted
 at `r` if and only if every arc of `H` is in `G`, `r` has no outgoing arc, every other vertex has
 exactly one outgoing arc, and every vertex reaches `r`, allowing a length-zero walk at `r`. -/
theorem isBranching_transpose_some_iff [DecidableEq V] :
    IsBranching G.transpose H.transpose (some r) ↔ (∀ u v, H.Edge u v → G.Edge u v) ∧
      (∀ v, ¬ H.Edge r v) ∧ (∀ v, v ≠ r → ∃! u, H.Edge v u) ∧ ∀ v, H.Reachable v r := by
  rw [isBranching_some_iff]
  simp only [edge_transpose, reachable_transpose_iff]
  exact and_congr_left' forall_comm

private theorem iterate_eq_of_walk {p : V → V}
    (next_eq : ∀ u v, H.Edge u v → p u = v) {n : Nat} {u v : V}
    (walk : H.Walk n u v) : (p^[n]) u = v := by
  induction n generalizing u with
  | zero => simpa only [iterate_zero, id_eq] using walk_zero_iff.mp walk
  | succ n ih =>
      obtain ⟨w, step, tail⟩ := walk_succ_iff.mp walk
      rw [iterate_succ_apply, next_eq u w step]
      exact ih tail

private theorem reachable_of_iterate_eq {p : V → V}
    (step : ∀ u, u ≠ r → H.Edge u (p u)) {n : Nat} {v : V}
    (reaches : (p^[n]) v = r) : H.Reachable v r := by
  rw [reachable_iff_reflTransGen]
  induction n generalizing v with
  | zero =>
      simp only [iterate_zero, id_eq] at reaches
      subst v
      exact .refl
  | succ n ih =>
      by_cases root : v = r
      · subst v
        exact .refl
      · rw [iterate_succ_apply] at reaches
        exact Relation.ReflTransGen.head (step v root) (ih reaches)

/-- **Parent maps for spanning in-arborescences.** On a common finite vertex type with decidable
 equality, `H` is a spanning in-arborescence of `G` rooted at `r` if and only if there is a map
 `p` fixing `r`, using an arc `v → p v` of `G` at each `v ≠ r`, and having, for each `v`, a
 natural-number iterate that sends `v` to `r`. The arcs of `H` must be exactly the pairs
 `(v, p v)` for `v ≠ r`; the fixed point at `r` does not add a loop. -/
theorem isBranching_transpose_some_iff_exists_parent [DecidableEq V] :
    IsBranching G.transpose H.transpose (some r) ↔
      ∃ p : V → V, p r = r ∧ (∀ v, v ≠ r → G.Edge v (p v)) ∧
        (∀ v, ∃ n : Nat, (p^[n]) v = r) ∧
        ∀ u v, H.Edge u v ↔ u ≠ r ∧ p u = v := by
  rw [isBranching_transpose_some_iff]
  constructor
  · rintro ⟨hsub, hsink, hdegree, hreach⟩
    let p (u : V) := if hu : u = r then r else (hdegree u hu).choose
    have hstep (u : V) (hu : u ≠ r) : H.Edge u (p u) := by
      simpa only [p, dite_eq_right hu] using (hdegree u hu).choose_spec.1
    have hgraph (u v : V) : H.Edge u v ↔ u ≠ r ∧ p u = v := by
      constructor
      · intro hv
        have hu : u ≠ r := fun hr => hsink v (hr ▸ hv)
        have unique := (hdegree u hu).choose_spec.2
        exact ⟨hu, (unique (p u) (hstep u hu)).trans (unique v hv).symm⟩
      · rintro ⟨hu, rfl⟩
        exact hstep u hu
    refine ⟨p, by simp [p], fun u hu => hsub u (p u) (hstep u hu), ?_, hgraph⟩
    intro u
    obtain ⟨n, hw⟩ := reachable_iff_exists_walk.mp (hreach u)
    exact ⟨n, iterate_eq_of_walk (fun a b h => ((hgraph a b).mp h).2) hw⟩
  · rintro ⟨p, _, hsub, hreach, hgraph⟩
    refine ⟨?_, fun v h => ((hgraph r v).mp h).1 rfl, ?_, ?_⟩
    · intro u v edge
      obtain ⟨hu, rfl⟩ := (hgraph u v).mp edge
      exact hsub u hu
    · intro u hu
      exact ⟨p u, (hgraph u (p u)).mpr ⟨hu, rfl⟩, fun v h => ((hgraph u v).mp h).2.symm⟩
    · intro v
      obtain ⟨n, hn⟩ := hreach v
      exact reachable_of_iterate_eq (fun u hu => (hgraph u (p u)).mpr ⟨hu, rfl⟩) hn

/-- **Parent-map arc cost.** On a finite vertex type with a `Fintype` enumeration and decidable
 equality, suppose the arcs of `H` are exactly `(v, p v)` for `v ≠ r`. For an arc-cost function
 `c` with values in an additive commutative monoid, the sum of `c v (p v)` over all vertices
 except `r` equals the sum over the ordered endpoint pairs that are arcs of `H`. Each pair
 contributes once, regardless of repeated neighbors in the adjacency lists. This is the
 endpoint-indexed form of the arc sum in Edmonds, *Optimum Branchings*, Section 2, p. 233. -/
theorem parent_cost_eq_sum_arcs [DecidableEq V] [Fintype V] {C : Type*} [AddCommMonoid C]
    {p : V → V} (hp : ∀ u v, H.Edge u v ↔ u ≠ r ∧ p u = v) (c : V → V → C) :
    (∑ v ∈ Finset.univ.erase r, c v (p v)) =
      ∑ e ∈ Finset.univ.filter (fun e : V × V => H.hasEdge e.1 e.2 = true), c e.1 e.2 := by
  let arc : V ↪ V × V := ⟨fun u => (u, p u), fun _ _ h => congrArg Prod.fst h⟩
  have arcs : (Finset.univ.erase r).map arc =
      Finset.univ.filter (fun e : V × V => H.hasEdge e.1 e.2 = true) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter,
      true_and, hasEdge_eq_true, hp]
    constructor
    · rintro ⟨w, hw, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨hw, rfl⟩
    · rintro ⟨hu, rfl⟩
      exact ⟨u, hu, rfl⟩
  rw [← arcs, Finset.sum_map]
  rfl

end Cslib.Algorithms.Lean.Arborescence
