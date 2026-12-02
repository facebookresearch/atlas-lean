/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Kruskal
public import CSLibExt.Algorithms.Lean.Graph.BottleneckPath
public import CSLibExt.Algorithms.Lean.Graph.BreadthFirstSearch.Parents.Correctness
public import CSLibExt.Algorithms.Lean.Graph.BreadthFirstSearch.Parents.Costs
public import CSLibExt.Algorithms.Lean.Graph.DirectedAdjacency.SimpleGraph
public import CSLibExt.Algorithms.Lean.DataStructures.UnionFind.SequenceCost
public import Cslib.Algorithms.Lean.MergeSort.MergeSort

import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Bottleneck paths in Kruskal's ranked forest

Compare the input edge ranks, accepting an edge precisely when it joins two components.
After the scan, run one breadth-first traversal of the selected forest and follow the saved
parents. If the integer ranks of nonloop edges preserve strict comparisons of their original
real weights, the returned path minimizes the largest original edge weight. Self-loops are
ignored and their ranks impose no conditions. The endpoints can be in a component of a
disconnected graph.

Here $m$ denotes the number of validated edges, including parallel occurrences. The work bounds
separately charge comparisons in the sort, the operations of the union-find scan and the events of
the traversal. They do not charge the construction of the input ranks or count every allocation.

## References

* T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms*,
  4th ed., §21.2 (Kruskal's algorithm).
* S. Har-Peled, *Geometric Approximation Algorithms*, Chapter 33, Claim 33.1.5 and its proof,
  <https://sarielhp.org/book/chapters/frechet.pdf> (bottleneck paths).
* R. E. Tarjan and J. van Leeuwen, *Worst-case analysis of set union algorithms*,
  J. ACM 31(2) (1984), §2, Theorem 2 (union by rank).
-/

public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Kruskal

open UnionFind

open Cslib.Algorithms.Lean.MinimumSpanningTree in
private theorem edgeListGraph_filter_weight {n : Nat} {G : SimpleGraph (Fin n)}
    (w : G.edgeSet → ℝ) (edges : List (WeightedEdge n)) (r : ℝ) :
    edgeListGraph (edges.filter (fun e => decide (edgeWeight w s(e.source, e.target) ≤ r))) =
      weightAtMost (edgeListGraph edges) w r := by
  ext u v
  change _ ↔ s(u, v) ∈ (weightAtMost (edgeListGraph edges) w r).edgeSet
  rw [mem_edgeSet_weightAtMost]
  change (_ ∧ ∃ e, _ ∧ _) ↔ (_ ∧ ∃ e, _ ∧ _) ∧ _
  constructor
  · rintro ⟨hne, e, he, ends⟩
    have ⟨he, hw⟩ := List.mem_filter.mp he
    have hpair := Sym2.eq_iff.mpr ends
    exact ⟨⟨hne, e, he, ends⟩, hpair ▸ of_decide_eq_true hw⟩
  · rintro ⟨⟨hne, e, he, ends⟩, hw⟩
    have hpair := Sym2.eq_iff.mpr ends
    exact ⟨hne, e, List.mem_filter.mpr ⟨he, decide_eq_true (hpair ▸ hw)⟩, ends⟩

open Cslib.Algorithms.Lean.MinimumSpanningTree in
/-- Kruskal preserves reachability at every real threshold when the integer ranks of
nonloop edges strictly preserve all strict comparisons of their real weights. -/
public theorem kruskal_reachable_weightAtMost_iff {n : Nat} (g : Graph n)
    (w : (edgeListGraph (validEdges g)).edgeSet → ℝ)
    (refines : ∀ a ∈ validEdges g, a.source ≠ a.target →
      ∀ b ∈ validEdges g, b.source ≠ b.target →
        edgeWeight w s(a.source, a.target) < edgeWeight w s(b.source, b.target) →
          a.weight < b.weight)
    (u v : Fin n) (r : ℝ) :
    (weightAtMost (edgeListGraph (kruskal g)) w r).Reachable u v ↔
      (weightAtMost (edgeListGraph (validEdges g)) w r).Reachable u v := by
  rw [← edgeListGraph_filter_weight, ← edgeListGraph_filter_weight,
    ← connected_iff_reachable_edgeListGraph, ← connected_iff_reachable_edgeListGraph]
  apply kruskal_connected_filter_nonloops_iff
  intro a ha hna b hb hnb hab hPb
  have hweights : a.weight ≤ b.weight := by
    obtain h | h := hab
    · exact Nat.le_of_lt h
    · exact Nat.le_of_eq h.1
  apply decide_eq_true
  apply le_trans _ (of_decide_eq_true hPb)
  exact le_of_not_gt (fun h => not_lt_of_ge hweights (refines b hb hnb a ha hna h))

open Cslib.Algorithms.Lean.MinimumSpanningTree in
/-- A path in the simple graph of Kruskal's selected edges minimizes the maximum original
edge weight, provided integer keys preserve strict weight comparisons between nonloop edges.
The original graph need not be connected. -/
public theorem walkBottleneck_kruskal {n : Nat} (g : Graph n)
    (w : (edgeListGraph (validEdges g)).edgeSet → ℝ)
    (refines : ∀ a ∈ validEdges g, a.source ≠ a.target →
      ∀ b ∈ validEdges g, b.source ≠ b.target →
        edgeWeight w s(a.source, a.target) < edgeWeight w s(b.source, b.target) →
          a.weight < b.weight)
    {u v : Fin n} {p : (edgeListGraph (kruskal g)).Walk u v} (hp : p.IsPath)
    (q : (edgeListGraph (validEdges g)).Walk u v) :
    walkBottleneck w p ≤ walkBottleneck w q := by
  let F := edgeListGraph (kruskal g)
  have hF : F.IsAcyclic := kruskal_edgeListGraph_isAcyclic g
  have bound (r : ℝ) (hq : walkBottleneck w q ≤ (r : WithBot ℝ)) :
      walkBottleneck w p ≤ (r : WithBot ℝ) := by
    have hq' := (walkBottleneck_le_iff w q r).mp hq
    have hreached : (weightAtMost (edgeListGraph (validEdges g)) w r).Reachable u v :=
      ⟨q.transfer _ fun e he =>
        mem_edgeSet_weightAtMost.mpr ⟨q.edges_subset_edgeSet he, hq' e he⟩⟩
    obtain ⟨p', hp'⟩ := ((kruskal_reachable_weightAtMost_iff g w refines u v r).mpr
      hreached).exists_isPath
    have hle : weightAtMost F w r ≤ F :=
      SimpleGraph.edgeSet_subset_edgeSet.mp fun _ he => (mem_edgeSet_weightAtMost.mp he).1
    have hpath : p'.mapLe hle = p :=
      congrArg Subtype.val ((hF.subsingleton_path u v).elim ⟨_, hp'.mapLe hle⟩ ⟨p, hp⟩)
    apply (walkBottleneck_le_iff w p r).mpr
    intro e he
    rw [← hpath, p'.edges_mapLe_eq_edges hle] at he
    exact (mem_edgeSet_weightAtMost.mp (p'.edges_subset_edgeSet he)).2
  by_cases hq : walkBottleneck w q = ⊥
  · by_cases hpbot : walkBottleneck w p = ⊥
    · rw [hpbot]
      exact bot_le
    · obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp hpbot
      have hb := bound (k - 1) (by rw [hq]; exact bot_le)
      rw [← hk, WithBot.coe_le_coe] at hb
      linarith
  · obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp hq
    rw [← hr]
    exact bound r hr.symm.le

private theorem validEdgesFrom_origin {n start : Nat} {raw : List RawEdge}
    {e : WeightedEdge n} (h : e ∈ validEdgesFrom n start raw) :
    ∃ j : Nat, ∃ hj : j < raw.length, e.ordinal = start + j ∧
      decodeAt n e.ordinal raw[j] = some e := by
  induction raw generalizing start with
  | nil => simp [validEdgesFrom] at h
  | cons a raw ih =>
    simp only [validEdgesFrom] at h
    cases found : decodeAt n start a with
    | none =>
      rw [found] at h
      obtain ⟨j, hj, hord, hfound⟩ := ih h
      exact ⟨j + 1, by simp; omega, by omega, hfound⟩
    | some out =>
      rw [found, List.mem_cons] at h
      rcases h with rfl | h
      · have ho : e.ordinal = start := by
          unfold decodeAt at found
          split at found <;> (try contradiction)
          split at found <;> (try contradiction)
          cases found
          rfl
        exact ⟨0, by simp, by simpa using ho, by rwa [ho]⟩
      · obtain ⟨j, hj, hord, hfound⟩ := ih h
        exact ⟨j + 1, by simp; omega, by omega, hfound⟩

private theorem validEdges_ordinal_inj {n : Nat} {g : Graph n} {x y : WeightedEdge n}
    (hx : x ∈ validEdges g) (hy : y ∈ validEdges g) (h : x.ordinal = y.ordinal) : x = y := by
  obtain ⟨i, hi, xi, hxi⟩ := validEdgesFrom_origin hx
  obtain ⟨j, hj, yj, hyj⟩ := validEdgesFrom_origin hy
  have he : i = j := by omega
  subst j
  rw [h, hyj] at hxi
  exact Option.some.inj hxi.symm

private abbrev EdgeCode (n : Nat) := (Nat ×ₗ Nat) ×ₗ (Fin n ×ₗ Fin n)

private def encodeEdge {n : Nat} (e : WeightedEdge n) : EdgeCode n :=
  toLex (toLex e.key, toLex (e.source, e.target))

private def decodeEdge {n : Nat} (e : EdgeCode n) : WeightedEdge n :=
  let p := ofLex e
  let key := ofLex p.1
  let ends := ofLex p.2
  ⟨key.2, ends.1, ends.2, key.1⟩

private theorem decodeEdge_encodeEdge {n : Nat} (e : WeightedEdge n) :
    decodeEdge (encodeEdge e) = e := by cases e; rfl

private theorem le_encodeEdge {n : Nat} {g : Graph n} {x y : WeightedEdge n}
    (hx : x ∈ validEdges g) (hy : y ∈ validEdges g) :
    encodeEdge x ≤ encodeEdge y ↔ KeyLE x.key y.key := by
  rw [encodeEdge, encodeEdge, Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex]
  change (_ ∨ toLex x.key = toLex y.key ∧ _) ↔ KeyLE x.key y.key
  by_cases h : x.ordinal = y.ordinal
  · have eq := validEdges_ordinal_inj hx hy h
    subst y
    simp [KeyLE]
  · simp only [KeyLE, WeightedEdge.key] at *
    exact by simp [h]; omega

/-- Compare validated edges by weight and original ordinal using the cost-counted merge sort. -/
public def orderedEdgesCounted {n : Nat} (g : Graph n) : TimeM Nat (List (WeightedEdge n)) :=
  (List.map decodeEdge) <$> TimeM.mergeSort ((validEdges g).map encodeEdge)

/-- The cost-counted sort returns exactly the order used by Kruskal's scan. -/
@[simp] public theorem orderedEdgesCounted_ret {n : Nat} (g : Graph n) :
    (orderedEdgesCounted g).ret = orderedEdges g := by
  have mapSort : (orderedEdges g).map encodeEdge =
      (TimeM.mergeSort ((validEdges g).map encodeEdge)).ret := by
    unfold orderedEdges sortEdges
    rw [TimeM.ret_mergeSortM]
    apply List.map_mergeSort
    intro x hx y hy
    change decide (KeyLE x.key y.key) = decide (encodeEdge x ≤ encodeEdge y)
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using (le_encodeEdge hx hy).symm
  rw [orderedEdgesCounted, TimeM.ret_map, ← mapSort, List.map_map]
  simp [Function.comp_def, decodeEdge_encodeEdge]

/-- Merge sorting $m$ validated edges takes at most $m\lceil\log_2 m\rceil$ comparisons. -/
public theorem orderedEdgesCounted_time_le {n : Nat} (g : Graph n) :
    (orderedEdgesCounted g).time ≤ (validEdges g).length * Nat.clog 2 (validEdges g).length := by
  simpa only [orderedEdgesCounted, TimeM.time_map, List.length_map] using
    TimeM.mergeSort_time ((validEdges g).map encodeEdge)

private structure RankedScanState (n : Nat) where
  forest : Batteries.UnionFind
  size_eq : forest.size = n
  chosenRev : List (WeightedEdge n)

private def rankedCheck (uf : Batteries.UnionFind) (x y : Fin uf.size) :
    Batteries.UnionFind × Bool :=
  let first := uf.find x
  let second := first.1.find (Fin.cast first.2.property.symm y)
  (second.1, first.2.val.val == second.2.val.val)

private theorem rankedCheck_spec (uf : Batteries.UnionFind) (x y : Fin uf.size) :
    (rankedCheck uf x y).1.size = uf.size ∧
    ((rankedCheck uf x y).2 = true ↔ Batteries.UnionFind.Equiv uf x.val y.val) ∧
    ∀ a b : Nat, Batteries.UnionFind.Equiv (rankedCheck uf x y).1 a b ↔
      Batteries.UnionFind.Equiv uf a b := by
  refine ⟨by simp [rankedCheck], ?_, ?_⟩
  · simp [rankedCheck, Batteries.UnionFind.Equiv]
  · intro a b
    simp [rankedCheck, Batteries.UnionFind.equiv_find]

private def rankedStep {n : Nat} (s : RankedScanState n) (e : WeightedEdge n) :
    RankedScanState n :=
  let x := Fin.cast s.size_eq.symm e.source
  let y := Fin.cast s.size_eq.symm e.target
  let check := rankedCheck s.forest x y
  have hc : check.1.size = n := (rankedCheck_spec s.forest x y).1.trans s.size_eq
  if check.2 then ⟨check.1, hc, s.chosenRev⟩
  else
    let x' := Fin.cast hc.symm e.source
    let y' := Fin.cast hc.symm e.target
    ⟨check.1.union x' y', (UnionByRank.size_union check.1 x' y').trans hc,
      e :: s.chosenRev⟩

private def scanCorresponds {n : Nat} (s : State n) (t : RankedScanState n) : Prop :=
  t.chosenRev = s.chosenRev ∧ ∀ x y : Fin n,
    Batteries.UnionFind.Equiv t.forest x.val y.val ↔ Equivalent s.forest x y

private theorem rankedStep_corresponds {n : Nat} {s : State n} {t : RankedScanState n}
    (hs : scanCorresponds s t) (e : WeightedEdge n) :
    scanCorresponds (s.step e) (rankedStep t e) := by
  let x := Fin.cast t.size_eq.symm e.source
  let y := Fin.cast t.size_eq.symm e.target
  let query := rankedCheck t.forest x y
  have spec := rankedCheck_spec t.forest x y
  have check : query.2 = true ↔ Equivalent s.forest e.source e.target := by
    simpa only [query, x, y, Fin.val_cast, hs.2] using spec.2.1
  by_cases joined : Equivalent s.forest e.source e.target
  · have j := check.mpr joined
    dsimp only [query, x, y] at j
    unfold scanCorresponds
    simp only [rankedStep, State.step, ite_eq_left joined, ite_eq_left j]
    exact ⟨hs.1, fun u v => (spec.2.2 u.val v.val).trans (hs.2 u v)⟩
  · have j : ¬query.2 = true := fun h => joined (check.mp h)
    dsimp only [query, x, y] at j
    unfold scanCorresponds
    simp only [rankedStep, State.step, ite_eq_right joined, ite_eq_right j]
    refine ⟨congrArg (e :: ·) hs.1, fun u v => ?_⟩
    rw [Batteries.UnionFind.equiv_union, equivalent_union_iff]
    have part (a b : Fin n) : Batteries.UnionFind.Equiv
        (rankedCheck t.forest (Fin.cast t.size_eq.symm e.source)
          (Fin.cast t.size_eq.symm e.target)).1 a.val b.val ↔ Equivalent s.forest a b :=
      (spec.2.2 a.val b.val).trans (hs.2 a b)
    simp only [Fin.val_cast, part]
    constructor
    · rintro (h | ⟨h, k⟩ | ⟨h, k⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h, k.symm⟩)
      · exact Or.inr (Or.inr ⟨h, k.symm⟩)
    · rintro (h | ⟨h, k⟩ | ⟨h, k⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h, k.symm⟩)
      · exact Or.inr (Or.inr ⟨h, k.symm⟩)

private theorem rankedFold_corresponds {n : Nat} {s : State n} {t : RankedScanState n}
    (hs : scanCorresponds s t) (edges : List (WeightedEdge n)) :
    scanCorresponds (scan s edges) (edges.foldl rankedStep t) := by
  induction edges generalizing s t with
  | nil => exact hs
  | cons e es ih => exact ih (rankedStep_corresponds hs e)

private def rankedAllocate : (n : Nat) → {f : Batteries.UnionFind // f.size = n}
  | 0 => ⟨Batteries.UnionFind.empty, rfl⟩
  | n + 1 =>
    let prev := rankedAllocate n
    ⟨prev.val.push, (UnionByRank.size_push _).trans (congrArg (· + 1) prev.property)⟩

private theorem rankedAllocate_equiv (n a b : Nat) :
    Batteries.UnionFind.Equiv (rankedAllocate n).val a b ↔ a = b := by
  induction n with
  | zero => exact Batteries.UnionFind.equiv_empty
  | succ n ih =>
    rw [rankedAllocate]
    exact Batteries.UnionFind.equiv_push.trans ih

private def initialRanked (n : Nat) : RankedScanState n :=
  let f := rankedAllocate n
  ⟨f.val, f.property, []⟩

private theorem initialRanked_corresponds (n : Nat) :
    scanCorresponds (⟨initialForest n, []⟩ : State n) (initialRanked n) := by
  refine ⟨rfl, fun u v => ?_⟩
  change Batteries.UnionFind.Equiv (rankedAllocate n).val u.val v.val ↔
    Equivalent (initialForest n) u v
  rw [rankedAllocate_equiv]
  simp [Equivalent, find, initialForest, Fin.val_inj]

/-- Kruskal's sorted edge scan with union by rank and path compression. -/
public def rankedKruskal {n : Nat} (g : Graph n) : List (WeightedEdge n) :=
  ((orderedEdgesCounted g).ret.foldl rankedStep (initialRanked n)).chosenRev.reverse

/-- The ranked scan selects the same input edge occurrences, in the same order, as Kruskal's
scan over the identical sorted input. -/
public theorem rankedKruskal_eq_kruskal {n : Nat} (g : Graph n) : rankedKruskal g = kruskal g := by
  unfold rankedKruskal kruskal
  rw [orderedEdgesCounted_ret,
    (rankedFold_corresponds (initialRanked_corresponds n) (orderedEdges g)).1]

private def rankedEdgeOps {n : Nat} (s : RankedScanState n) (e : WeightedEdge n) :
    List UnionByRank.Op :=
  let answer := rankedCheck s.forest (Fin.cast s.size_eq.symm e.source)
    (Fin.cast s.size_eq.symm e.target)
  [.find e.source.val, .find e.target.val] ++
    (if answer.2 then [] else [.union e.source.val e.target.val])

private theorem run_append_forest (a b : List UnionByRank.Op) (f : Batteries.UnionFind) :
    (UnionByRank.run (a ++ b) f).1 = (UnionByRank.run b (UnionByRank.run a f).1).1 := by
  induction a generalizing f with
  | nil => rfl
  | cons op es ih => exact ih (UnionByRank.step f op).1

private theorem rankedFind_step_ret (f : Batteries.UnionFind) (x : Nat) (h : x < f.size) :
    (UnionByRank.step f (.find x)).1 = (f.find ⟨x, h⟩).1 := by
  simp only [UnionByRank.step, dite_eq_left h]

private theorem rankedCheck_replay (f : Batteries.UnionFind) (u v : Fin f.size) :
    (UnionByRank.run [.find u.val, .find v.val] f).1 = (rankedCheck f u v).1 := by
  have hv : v.val < (f.find u).1.size := by
    rw [Batteries.UnionFind.find_size]
    exact v.isLt
  change (UnionByRank.step (UnionByRank.step f (.find u.val)).1 (.find v.val)).1 = _
  rw [rankedFind_step_ret _ _ u.isLt, rankedFind_step_ret _ _ hv]
  rfl

private theorem rankedStep_replay {n : Nat} (s : RankedScanState n) (e : WeightedEdge n) :
    (UnionByRank.run (rankedEdgeOps s e) s.forest).1 = (rankedStep s e).forest := by
  unfold rankedEdgeOps rankedStep
  dsimp only
  rw [run_append_forest]
  let x := Fin.cast s.size_eq.symm e.source
  let y := Fin.cast s.size_eq.symm e.target
  let check := rankedCheck s.forest x y
  have hcheck : (UnionByRank.run [.find e.source.val, .find e.target.val] s.forest).1 =
      check.1 := by
    simpa only [x, y, Fin.val_cast] using rankedCheck_replay s.forest x y
  rw [hcheck]
  have hc : check.1.size = n := (rankedCheck_spec s.forest x y).1.trans s.size_eq
  have hx : e.source.val < check.1.size := by rw [hc]; exact e.source.isLt
  have hy : e.target.val < check.1.size := by rw [hc]; exact e.target.isLt
  by_cases h : check.2 = true
  · have eq : (rankedCheck s.forest (Fin.cast s.size_eq.symm e.source)
        (Fin.cast s.size_eq.symm e.target)).2 = true := h
    simp only [ite_eq_left eq, UnionByRank.run]
    rfl
  · have ne : ¬(rankedCheck s.forest (Fin.cast s.size_eq.symm e.source)
        (Fin.cast s.size_eq.symm e.target)).2 = true := h
    have hxy : e.source.val < check.1.size ∧ e.target.val < check.1.size := ⟨hx, hy⟩
    simp only [ite_eq_right ne, UnionByRank.run, UnionByRank.step, dite_eq_left hxy]
    rfl

private def rankedScanOps {n : Nat} (s : RankedScanState n) : List (WeightedEdge n) →
    List UnionByRank.Op
  | [] => []
  | e :: es => rankedEdgeOps s e ++ rankedScanOps (rankedStep s e) es

private theorem rankedScan_replay {n : Nat} (s : RankedScanState n)
    (edges : List (WeightedEdge n)) :
    (UnionByRank.run (rankedScanOps s edges) s.forest).1 = (edges.foldl rankedStep s).forest := by
  induction edges generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [rankedScanOps, run_append_forest, rankedStep_replay, List.foldl_cons, ih]

private theorem rankedScanOps_counts {n : Nat} (s : RankedScanState n)
    (edges : List (WeightedEdge n)) :
    UnionByRank.numMakeSet (rankedScanOps s edges) = 0 ∧
      UnionByRank.numFinds (rankedScanOps s edges) ≤ 4 * edges.length := by
  induction edges generalizing s with
  | nil => exact ⟨rfl, Nat.zero_le _⟩
  | cons e es ih =>
    obtain ⟨hm, hf⟩ := ih (rankedStep s e)
    simp only [rankedScanOps, rankedEdgeOps, List.cons_append, List.nil_append, List.length_cons]
    split <;> simp [UnionByRank.numMakeSet, UnionByRank.numFinds, hm] <;> omega

private theorem makeSet_replay (n : Nat) :
    (UnionByRank.run (List.replicate n .makeSet) Batteries.UnionFind.empty).1 =
      (initialRanked n).forest := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_add, run_append_forest, ih]
    rfl

private def rankedKruskalTrace {n : Nat} (g : Graph n) : List UnionByRank.Op :=
  List.replicate n .makeSet ++ rankedScanOps (initialRanked n) (orderedEdges g)

private theorem rankedKruskalTrace_replay {n : Nat} (g : Graph n) :
    (UnionByRank.run (rankedKruskalTrace g) Batteries.UnionFind.empty).1 =
      ((orderedEdges g).foldl rankedStep (initialRanked n)).forest := by
  rw [rankedKruskalTrace, run_append_forest, makeSet_replay, rankedScan_replay]

private theorem makeSet_prefix_counts (n : Nat) (ops : List UnionByRank.Op) :
    UnionByRank.numMakeSet (List.replicate n .makeSet ++ ops) = n + UnionByRank.numMakeSet ops ∧
    UnionByRank.numFinds (List.replicate n .makeSet ++ ops) = UnionByRank.numFinds ops := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, UnionByRank.numMakeSet,
      UnionByRank.numFinds, ih.1, ih.2, Nat.add_right_comm, and_self]

/-- Union-find operations executed by Kruskal's ranked scan, measured by make-sets, find-path
visits and links. This statistic does not charge an implementation for replaying the trace. -/
public def rankedKruskalUnionFindWork {n : Nat} (g : Graph n) : Nat :=
  (UnionByRank.run (rankedKruskalTrace g) Batteries.UnionFind.empty).2

/-- **Union-find work of Kruskal's ranked scan.** Starting from $n$ make-set operations,
the scan uses two finds per valid input edge and one further union for each accepted edge.
Charging the size of each find path and one unit per link as in union-by-rank's cost model,
its union-find work on $m$ valid edges is at most $n + 4m(\lfloor\log_2 n\rfloor+2)$.
This counts the union-find phase, not sorting, input conversion, or traversal. -/
public theorem rankedKruskalUnionFindWork_le {n : Nat} (g : Graph n) :
    rankedKruskalUnionFindWork g ≤
      n + 4 * (orderedEdges g).length * (Nat.log 2 n + 2) := by
  have counts := rankedScanOps_counts (initialRanked n) (orderedEdges g)
  have pref := makeSet_prefix_counts n (rankedScanOps (initialRanked n) (orderedEdges g))
  have bound := UnionByRank.run_empty_cost_le_log (rankedKruskalTrace g)
  rw [rankedKruskalTrace, pref.1, pref.2, counts.1, Nat.add_zero] at bound
  unfold rankedKruskalUnionFindWork
  exact bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ counts.2) _)

private def extendAdjacency {n : Nat} (adj : Array (List (Fin n))) (e : WeightedEdge n) :
    Array (List (Fin n)) :=
  (adj.modify e.source.val (e.target :: ·)).modify e.target.val (e.source :: ·)

private theorem mem_modified {n : Nat} (adj : Array (List (Fin n)))
    (i : Nat) (a u v : Fin n) (hu : u.val < adj.size) :
    v ∈ (adj.modify i (a :: ·)).getD u.val [] ↔
      v ∈ adj.getD u.val [] ∨ i = u.val ∧ a = v := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h : i = u.val
  · subst i
    simp only [ite_true, Array.getElem?_eq_some_getElem adj u.val hu, Option.map_some,
      Option.getD_some, List.mem_cons, true_and]
    exact or_comm.trans (or_congr_right eq_comm)
  · simp [h]

private def ListsEdge {n : Nat} (e : WeightedEdge n) (u v : Fin n) : Prop :=
  (u = e.source ∧ v = e.target) ∨ (u = e.target ∧ v = e.source)

private theorem extendAdjacency_mem {n : Nat} (adj : Array (List (Fin n))) (e : WeightedEdge n)
    (u v : Fin n) (hu : u.val < adj.size) :
    v ∈ (extendAdjacency adj e).getD u.val [] ↔ v ∈ adj.getD u.val [] ∨ ListsEdge e u v := by
  unfold extendAdjacency
  rw [mem_modified _ _ _ _ _ (by simpa using hu), mem_modified _ _ _ _ _ hu, or_assoc]
  simp only [ListsEdge, Fin.val_inj]
  exact or_congr_right <| or_congr (and_congr eq_comm eq_comm) (and_congr eq_comm eq_comm)

private theorem edgeAdjacency_mem_foldl {n : Nat} (edges : List (WeightedEdge n))
    (adj : Array (List (Fin n))) (u v : Fin n) (hu : u.val < adj.size) :
    v ∈ (edges.foldl extendAdjacency adj).getD u.val [] ↔
      v ∈ adj.getD u.val [] ∨ ∃ e ∈ edges, ListsEdge e u v := by
  induction edges generalizing adj with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons, ih _ (by simpa [extendAdjacency] using hu),
      extendAdjacency_mem _ _ _ _ hu, or_assoc]
    simp only [List.mem_cons]
    constructor
    · rintro (h | h | ⟨f, hf, hfv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, Or.inl rfl, h⟩
      · exact Or.inr ⟨f, Or.inr hf, hfv⟩
    · rintro (h | ⟨f, rfl | hf, hfv⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl hfv)
      · exact Or.inr (Or.inr ⟨f, hf, hfv⟩)

private def edgeAdjacency {n : Nat} (edges : List (WeightedEdge n)) : DirectedAdjacency (Fin n) :=
  let adj := edges.foldl extendAdjacency (Array.replicate n [])
  ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange, fun u => adj.getD u.val []⟩

private theorem edgeAdjacency_edge {n : Nat} (edges : List (WeightedEdge n)) (u v : Fin n) :
    (edgeAdjacency edges).Edge u v ↔ ∃ e ∈ edges, ListsEdge e u v := by
  change v ∈ (edges.foldl extendAdjacency (Array.replicate n [])).getD u.val [] ↔ _
  rw [edgeAdjacency_mem_foldl _ _ _ _ (by simp)]
  simp [Array.getD_eq_getD_getElem?, u.isLt]

private theorem edgeAdjacency_symmetric {n : Nat} (edges : List (WeightedEdge n)) :
    Std.Symm (edgeAdjacency edges).Edge := by
  constructor
  intro u v h
  obtain ⟨e, he, hh | hh⟩ := (edgeAdjacency_edge edges u v).mp h
  · exact (edgeAdjacency_edge edges v u).mpr ⟨e, he, Or.inr ⟨hh.2, hh.1⟩⟩
  · exact (edgeAdjacency_edge edges v u).mpr ⟨e, he, Or.inl ⟨hh.2, hh.1⟩⟩

private theorem toSimpleGraph_edgeAdjacency {n : Nat} (edges : List (WeightedEdge n)) :
    (edgeAdjacency edges).toSimpleGraph = edgeListGraph edges := by
  ext u v
  rw [DirectedAdjacency.toSimpleGraph_adj]
  change (_ ∧ (_ ∨ _)) ↔ (_ ∧ ∃ e, _ ∧ _)
  constructor
  · rintro ⟨hne, he | he⟩
    · exact ⟨hne, (edgeAdjacency_edge edges u v).mp he⟩
    · exact ⟨hne, (edgeAdjacency_edge edges u v).mp ((edgeAdjacency_symmetric edges).symm _ _ he)⟩
  · rintro ⟨hne, he⟩
    exact ⟨hne, Or.inl ((edgeAdjacency_edge edges u v).mpr he)⟩

open BreadthFirstSearch in
/-- Search the forest of Kruskal's ranked scan once, then recover the path to the target. -/
public def rankedKruskalPath {n : Nat} (g : Graph n) (u v : Fin n) :
    TimeM Nat (Option (List (Fin n))) := do
  let forest ← bfsWithParents (edgeAdjacency (rankedKruskal g)) u
  forest.pathTo? u v

private theorem rankedAdjacency_edge_le {n : Nat} (g : Graph n) (u v : Fin n)
    (h : (edgeAdjacency (rankedKruskal g)).Edge u v) :
    (edgeListGraph (kruskal g)).Adj u v := by
  rw [rankedKruskal_eq_kruskal] at h
  obtain ⟨e, he, huv⟩ := (edgeAdjacency_edge _ _ _).mp h
  refine ⟨?_, e, he, huv⟩
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := huv
  · exact kruskal_noLoop g he
  · exact (kruskal_noLoop g he).symm

open BreadthFirstSearch in
/-- The traversal returns no path exactly for endpoints disconnected in the input graph. -/
public theorem rankedKruskalPath_eq_none_iff {n : Nat} (g : Graph n) (u v : Fin n) :
    (rankedKruskalPath g u v).ret = none ↔ ¬ (edgeListGraph (validEdges g)).Reachable u v := by
  unfold rankedKruskalPath
  rw [TimeM.ret_bind, BFSForest.pathTo?_eq_none_iff,
    ← DirectedAdjacency.reachable_toSimpleGraph_iff (edgeAdjacency_symmetric _),
    toSimpleGraph_edgeAdjacency, rankedKruskal_eq_kruskal, ← connected_iff_reachable_edgeListGraph,
    ← connected_iff_reachable_edgeListGraph]
  have hh := kruskal_connected_filter_nonloops_iff g (fun _ => true)
    (fun _ _ _ _ _ _ _ hb => hb) u v
  simpa only [List.filter_true] using not_congr hh

open BreadthFirstSearch Cslib.Algorithms.Lean.MinimumSpanningTree in
/-- If the traversal of the ranked forest returns a path, it represents a simple walk
minimizing the largest original weight among input walks between the endpoints, provided that
strict weight comparisons between nonloop edges are preserved by the input integer ranks. -/
public theorem rankedKruskalPath_spec {n : Nat} (g : Graph n)
    (w : (edgeListGraph (validEdges g)).edgeSet → ℝ)
    (refines : ∀ a ∈ validEdges g, a.source ≠ a.target →
      ∀ b ∈ validEdges g, b.source ≠ b.target →
        edgeWeight w s(a.source, a.target) < edgeWeight w s(b.source, b.target) →
          a.weight < b.weight)
    (u v : Fin n) {path : List (Fin n)} (h : (rankedKruskalPath g u v).ret = some path) :
    ∃ p : (edgeListGraph (kruskal g)).Walk u v, p.IsPath ∧ p.support = path ∧
      ∀ q : (edgeListGraph (validEdges g)).Walk u v, walkBottleneck w p ≤ walkBottleneck w q := by
  simp only [rankedKruskalPath, TimeM.ret_bind] at h
  obtain ⟨_, chain, unique, _, _⟩ := BFSForest.pathTo?_spec _ _ _ _ h
  have chain' : path.IsChain (edgeListGraph (kruskal g)).Adj :=
    chain.isChain.imp (fun {a b} e => rankedAdjacency_edge_le g a b e)
  let q := SimpleGraph.Walk.ofSupport path chain.ne_nil chain'
  let p := q.copy chain.head_eq chain.getLast_eq
  have hp : p.support = path := by simp [p, q]
  have simple : p.IsPath := .mk' (hp.symm ▸ unique)
  exact ⟨p, simple, hp, walkBottleneck_kruskal g w refines simple⟩

open scoped BigOperators in
private def neighborEntries {n : Nat} (adj : Array (List (Fin n))) : Nat :=
  ∑ u : Fin n, (adj.getD u.val []).length

open scoped BigOperators in
private theorem neighborEntries_modify {n : Nat} (adj : Array (List (Fin n))) (i a : Fin n)
    (hsize : n ≤ adj.size) :
    neighborEntries (adj.modify i.val (a :: ·)) = neighborEntries adj + 1 := by
  unfold neighborEntries
  have expand : ∀ u : Fin n, ((adj.modify i.val (a :: ·)).getD u.val []).length =
      (adj.getD u.val []).length + if i = u then 1 else 0 := by
    intro u
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Fin.val_inj]
    by_cases h : i = u
    · subst u
      have hi := i.isLt.trans_le hsize
      simp [Array.getElem?_eq_some_getElem adj i.val hi]
    · simp [h]
  simp_rw [expand, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

private theorem neighborEntries_extend {n : Nat} (adj : Array (List (Fin n)))
    (e : WeightedEdge n) (hsize : n ≤ adj.size) :
    neighborEntries (extendAdjacency adj e) = neighborEntries adj + 2 := by
  unfold extendAdjacency
  rw [neighborEntries_modify _ _ _ (by simpa using hsize), neighborEntries_modify _ _ _ hsize]

private theorem neighborEntries_fold {n : Nat} (edges : List (WeightedEdge n))
    (adj : Array (List (Fin n))) (hsize : n ≤ adj.size) :
    neighborEntries (edges.foldl extendAdjacency adj) = neighborEntries adj + 2 * edges.length := by
  induction edges generalizing adj with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons, ih _ (by simpa [extendAdjacency] using hsize),
      neighborEntries_extend _ _ hsize]
    simp only [List.length_cons]
    omega

open scoped BigOperators in
private theorem edgeAdjacency_entryCount {n : Nat} (edges : List (WeightedEdge n)) :
    (edgeAdjacency edges).adjacencyEntryCount = 2 * edges.length := by
  rw [DirectedAdjacency.adjacencyEntryCount_eq_sum]
  change neighborEntries (edges.foldl extendAdjacency (Array.replicate n [])) = _
  rw [neighborEntries_fold _ _ (by simp)]
  have empty : neighborEntries (Array.replicate n ([] : List (Fin n))) = 0 := by
    unfold neighborEntries
    have zero (u : Fin n) : ((Array.replicate n ([] : List (Fin n))).getD u.val []).length = 0 := by
      simp [Array.getD_eq_getD_getElem?, u.isLt]
    simp only [zero, Finset.sum_const_zero]
  rw [empty, Nat.zero_add]

open BreadthFirstSearch in
/-- The final traversal and path reconstruction take at most $6n+2f+2$ operations
in the BFS event model, where $f$ is the number of selected edges. The count excludes
sorting, the union-find scan, and constructing the adjacency lists. -/
public theorem rankedKruskalPath_traversal_time_le {n : Nat} (g : Graph n) (u v : Fin n) :
    (rankedKruskalPath g u v).time ≤ 6 * n + 2 * (rankedKruskal g).length + 2 := by
  let a := edgeAdjacency (rankedKruskal g)
  let q := (bfsWithParents a u).ret.pathTo? u v
  have bfsCost := bfsWithParents_time_le a u
  change (bfsWithParents a u).time ≤ 3 * (List.finRange n).length + a.adjacencyEntryCount
    at bfsCost
  rw [List.length_finRange, show a.adjacencyEntryCount = 2 * (rankedKruskal g).length from
    edgeAdjacency_entryCount _] at bfsCost
  have qCost : q.time ≤ 3 * n + 2 := by
    cases h : q.ret with
    | none =>
      have hnone := (BFSForest.pathTo?_eq_none_iff a u v).mp h
      change ((bfsWithParents a u).ret.pathTo? u v).time ≤ _
      rw [BFSForest.pathTo?_time_of_not_reachable a u v hnone]
      omega
    | some path =>
      obtain ⟨_, _, hp, ⟨dist, found, hlen⟩, _⟩ := BFSForest.pathTo?_spec a u v path h
      have nlen := hp.length_le_of_subset (l₂ := List.finRange n) (fun x _ => List.mem_finRange x)
      rw [List.length_finRange, hlen] at nlen
      change ((bfsWithParents a u).ret.pathTo? u v).time ≤ _
      rw [BFSForest.pathTo?_time a u v dist found]
      omega
  unfold rankedKruskalPath
  rw [TimeM.time_bind]
  change (bfsWithParents a u).time + q.time ≤ _
  omega

/-- The sum of sorting comparisons, ranked union-find operations, and the final breadth-first
traversal and path-reconstruction events. Input validation, construction of ranks and adjacency
lists, and allocation costs are not included. -/
public def rankedKruskalPathWork {n : Nat} (g : Graph n) (u v : Fin n) : Nat :=
  (orderedEdgesCounted g).time + rankedKruskalUnionFindWork g + (rankedKruskalPath g u v).time

/-- A combined operation bound for the ranked Kruskal path algorithm. For $n$ vertices, $m$
validated input edges, and $f$ selected edges, the three phases cost at most
$m\lceil\log_2 m\rceil$, $n+4m(\lfloor\log_2 n\rfloor+2)$, and $6n+2f+2$, respectively. -/
public theorem rankedKruskalPathWork_le {n : Nat} (g : Graph n) (u v : Fin n) :
    rankedKruskalPathWork g u v ≤
      let m := (validEdges g).length
      m * Nat.clog 2 m + (n + 4 * m * (Nat.log 2 n + 2)) +
        (6 * n + 2 * (rankedKruskal g).length + 2) := by
  have length_eq : (orderedEdges g).length = (validEdges g).length :=
    (List.mergeSort_perm (validEdges g) _).length_eq
  unfold rankedKruskalPathWork
  exact Nat.add_le_add (Nat.add_le_add (orderedEdgesCounted_time_le g)
    (length_eq ▸ rankedKruskalUnionFindWork_le g)) (rankedKruskalPath_traversal_time_le g u v)

private theorem length_le_of_nodup_pairs {n : Nat} (g : Graph n)
    (h : ((validEdges g).map (fun e ↦ (e.source, e.target))).Nodup) :
    (validEdges g).length ≤ n * n := by
  let xs := (validEdges g).map (fun e ↦ (e.source, e.target))
  have hxs : xs.toFinset.card = (validEdges g).length := by
    rw [List.toFinset_card_of_nodup h, List.length_map]
  have hc := Finset.card_le_univ xs.toFinset
  simpa [hxs, Fintype.card_prod] using hc

private theorem sort_bound_on_pairs {n m : Nat} (hm : m ≤ n * n) :
    m * Nat.clog 2 m ≤ 2 * (m * Nat.clog 2 n) := by
  have hb : 1 < (2 : Nat) := by decide
  have hn := Nat.le_pow_clog hb n
  have hp : m ≤ 2 ^ (Nat.clog 2 n + Nat.clog 2 n) := by
    rw [Nat.pow_add]
    exact hm.trans (Nat.mul_le_mul hn hn)
  have hs := Nat.mul_le_mul_left m ((Nat.clog_le_iff_le_pow hb).2 hp)
  rw [Nat.mul_add] at hs
  omega

/-- With no repeated ordered endpoint pair among the valid occurrences (in particular for a
simple graph listed once per edge), the measured phases cost at most
$7n + 6m\lceil\log_2 n\rceil + 10m + 2$. Here $m$ counts valid edges, not invalid inputs. -/
public theorem rankedKruskalPathWork_le_of_nodup_pairs {n : Nat} (g : Graph n) (u v : Fin n)
    (h : ((validEdges g).map (fun e ↦ (e.source, e.target))).Nodup) :
    rankedKruskalPathWork g u v ≤
      7 * n + 6 * ((validEdges g).length * Nat.clog 2 n) + 10 * (validEdges g).length + 2 := by
  let m := (validEdges g).length
  have hs : m * Nat.clog 2 m ≤ 2 * (m * Nat.clog 2 n) :=
    sort_bound_on_pairs (length_le_of_nodup_pairs g h)
  have hl := Nat.mul_le_mul_left m (Nat.log_le_clog 2 n)
  have hf : (rankedKruskal g).length ≤ m := by
    rw [rankedKruskal_eq_kruskal]
    exact kruskal_length_le_validEdges g
  refine (rankedKruskalPathWork_le g u v).trans ?_
  change m * Nat.clog 2 m + (n + 4 * m * (Nat.log 2 n + 2)) +
    (6 * n + 2 * (rankedKruskal g).length + 2) ≤ 7 * n + 6 * (m * Nat.clog 2 n) + 10 * m + 2
  rw [Nat.mul_assoc, Nat.mul_add]
  omega

end Cslib.Algorithms.Lean.Kruskal
