/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EdgeDisjointPathsPlanarDefs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.Graph.FiveColorTheorem

namespace MetaMathlibExt.Complexity.NPComplete.EdgeDisjointPathsPlanar

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.DisjointConnectingPaths

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DisjointConnectingPathsInstance) :
    edgeDisjointPathsPlanarDec (bitEncode i) = true ↔
      WellFormed i ∧ EdgeDisjointPathsPlanarFeasible i := by
  simp [edgeDisjointPathsPlanarDec, bitDecode_bitEncode]

open SimpleGraph (Segment)

/-- Adjacency in an edge-list graph: distinct vertices with the edge listed in either
orientation. -/
private theorem adj_iff {n : ℕ} (es : List (ℕ × ℕ)) (u v : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) := by
  simp [Cslib.Complexity.Karp.edgeGraph]

/-- A walk between distinct vertices starts with an edge at its first vertex. -/
private theorem first_adj {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (h : u ≠ v) : ∃ w, G.Adj u w ∧ s(u, w) ∈ p.edges := by
  cases p with
  | nil => exact absurd rfl h
  | cons ha p => exact ⟨_, ha, by simp⟩

/-- A closed segment does not depend on the order of its endpoints. -/
private theorem segment_comm (a b : ℝ × ℝ) : Segment a b = Segment b a := by
  ext p
  constructor <;> rintro ⟨t, h0, h1, hx, hy⟩ <;>
    exact ⟨1 - t, by linarith, by linarith, by rw [hx]; ring, by rw [hy]; ring⟩

/-- An edge-list graph is planar when an injective drawing `f` of its vertices makes the segments
of any two entries of the list meet only in common endpoints. -/
private theorem edgeGraph_isPlanar {n : ℕ} (es : List (ℕ × ℕ)) (f : ℕ → ℝ × ℝ)
    (hinj : ∀ a < n, ∀ b < n, f a = f b → a = b)
    (hes : es.Pairwise fun e e' =>
      Segment (f e.1) (f e.2) ∩ Segment (f e'.1) (f e'.2) ⊆
        {f e.1, f e.2} ∩ {f e'.1, f e'.2}) :
    (Cslib.Complexity.Karp.edgeGraph n es).IsPlanar := by
  have key : ∀ e ∈ es, ∀ e' ∈ es, e ≠ e' →
      Segment (f e.1) (f e.2) ∩ Segment (f e'.1) (f e'.2) ⊆
        {f e.1, f e.2} ∩ {f e'.1, f e'.2} := by
    let : Std.Symm fun e e' : ℕ × ℕ =>
        Segment (f e.1) (f e.2) ∩ Segment (f e'.1) (f e'.2) ⊆
          {f e.1, f e.2} ∩ {f e'.1, f e'.2} :=
      ⟨fun e e' h => by rwa [Set.inter_comm, Set.inter_comm {f e'.1, f e'.2}]⟩
    exact hes.forall
  right
  refine ⟨fun v => f v, fun a b h => Fin.ext (hinj _ a.2 _ b.2 h),
    fun v w h e => h.ne (Fin.ext (hinj _ v.2 _ w.2 e)), ?_⟩
  intro v w x y h₁ h₂ hne
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h₁ h₂
  have hne' : ∀ {a b c d : Fin n}, ({a, b} : Set (Fin n)) ≠ {c, d} →
      ((a : ℕ), (b : ℕ)) ≠ ((c : ℕ), (d : ℕ)) := fun h e => by
    simp only [Prod.mk.injEq] at e
    exact h (by rw [Fin.ext e.1, Fin.ext e.2])
  have h₂' : ({v, w} : Set (Fin n)) ≠ {y, x} := by rwa [Set.pair_comm y]
  have h₃' : ({w, v} : Set (Fin n)) ≠ {x, y} := by rwa [Set.pair_comm w]
  have h₄' : ({w, v} : Set (Fin n)) ≠ {y, x} := by rwa [Set.pair_comm w, Set.pair_comm y]
  rcases h₁.2 with h₁ | h₁ <;> rcases h₂.2 with h₂ | h₂
  · exact key _ h₁ _ h₂ (hne' hne)
  · simpa only [segment_comm (f y), Set.pair_comm (f y)] using key _ h₁ _ h₂ (hne' h₂')
  · simpa only [segment_comm (f w), Set.pair_comm (f w)] using key _ h₁ _ h₂ (hne' h₃')
  · simpa only [segment_comm (f w), Set.pair_comm (f w), segment_comm (f y),
      Set.pair_comm (f y)] using key _ h₁ _ h₂ (hne' h₄')

/-- The edges of the complete graph on six vertices. -/
private abbrev k6 : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4),
    (2, 5), (3, 4), (3, 5), (4, 5)]

/-- The edge list `k6` gives the complete graph on six vertices. -/
private theorem k6_graph : Cslib.Complexity.Karp.edgeGraph 6 k6 = ⊤ := by
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The complete graph on six vertices is not planar: by the five color theorem a planar graph
is 5-colorable, but six pairwise adjacent vertices need six colors. -/
private theorem k6_not_isPlanar : ¬ (Cslib.Complexity.Karp.edgeGraph 6 k6).IsPlanar := by
  rw [k6_graph]
  intro h
  obtain ⟨c⟩ := MetaMathlibExt.five_color_theorem _ h
  exact c.colorable.cliqueFree (show 5 < 6 by decide) Finset.univ
    ⟨fun x _ y _ hxy => (SimpleGraph.top_adj x y).2 hxy, by simp⟩
/-- A single edge `0 - 1` is planar on any number of vertices. -/
private theorem edge_isPlanar (n : ℕ) : (Cslib.Complexity.Karp.edgeGraph n [(0, 1)]).IsPlanar :=
  edgeGraph_isPlanar _ (fun k => ((k : ℝ), 0))
    (fun a _ b _ h => by simpa using congrArg Prod.fst h) (by simp)

/-- The two edges `0 - 1` and `2 - 3`, drawn at heights `0` and `1`, are planar. -/
private theorem twoEdges_isPlanar :
    (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (2, 3)]).IsPlanar := by
  refine edgeGraph_isPlanar _ (fun k => ((k : ℝ), ((k / 2 : ℕ) : ℝ)))
    (fun a _ b _ h => by simpa using congrArg Prod.fst h) ?_
  refine List.pairwise_pair.mpr ?_
  rintro p ⟨⟨t, -, -, -, hy⟩, ⟨s, -, -, -, hy'⟩⟩
  norm_num at hy hy'
  linarith

/-- The path `0 - 1 - 2`, drawn on a line, is planar: its two segments meet only in `1`. -/
private theorem path_isPlanar : (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)]).IsPlanar := by
  refine edgeGraph_isPlanar _ (fun k => ((k : ℝ), 0))
    (fun a _ b _ h => by simpa using congrArg Prod.fst h) ?_
  refine List.pairwise_pair.mpr ?_
  rintro p ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
  norm_num at hx hy hx' hy'
  have e : p = (((1 : ℕ) : ℝ), 0) := Prod.ext (by push_cast; linarith) hy
  subst e
  simp

/-- The edge `0 - 1` with the pair `(0, 1)` once. -/
private abbrev once : DisjointConnectingPathsInstance := (2, [(0, 1)], [(0, 1)])

/-- The edge `0 - 1` with the pair `(0, 1)` twice. -/
private abbrev twice : DisjointConnectingPathsInstance := (2, [(0, 1)], [(0, 1), (0, 1)])

/-- The path `0 - 1 - 2` with the pairs `(0, 1)` and `(1, 2)`. -/
private abbrev shared : DisjointConnectingPathsInstance := (3, [(0, 1), (1, 2)], [(0, 1), (1, 2)])

/-- `once` is well formed. -/
private theorem once_wellFormed : WellFormed once :=
  ⟨by decide, by decide, edge_isPlanar 2⟩

/-- `twice` is well formed: a pair may repeat. -/
private theorem twice_wellFormed : WellFormed twice :=
  ⟨by decide, by decide, edge_isPlanar 2⟩

/-- The edge is the path of `once`. -/
private theorem once_feasible : EdgeDisjointPathsPlanarFeasible once := by
  have h01 : (Graph once).Adj 0 1 := (adj_iff _ _ _).2 (by decide)
  exact ⟨fun _ => ⟨0, 1, h01.toWalk⟩, fun j => by fin_cases j; exact ⟨rfl, rfl, h01.isPath_toWalk⟩,
    fun j l h => by fin_cases j; fin_cases l; exact absurd rfl h⟩

/-- Every path from `0` to `1` uses the one edge, so two of them share it. -/
private theorem twice_infeasible : ¬ EdgeDisjointPathsPlanarFeasible twice := by
  rintro ⟨paths, hp, hd⟩
  have key : ∀ j, s((0 : Fin 2), 1) ∈ (paths j).2.2.edges := by
    intro j
    obtain ⟨h1, h2, -⟩ := hp j
    have hj : twice.2.2.get j = (0, 1) := by fin_cases j <;> rfl
    rw [hj] at h1 h2
    generalize paths j = q at h1 h2 ⊢
    obtain ⟨u, v, p⟩ := q
    obtain rfl : u = 0 := Fin.ext h1
    obtain rfl : v = 1 := Fin.ext h2
    obtain ⟨w, hw, hmem⟩ := first_adj p (by decide)
    have hw1 : w = 1 := by
      have := (adj_iff _ _ _).1 hw
      clear hmem hw
      revert this
      revert w
      decide
    subst hw1
    exact hmem
  exact hd ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (key _) (key _)

/-- Paths need only be edge-disjoint: `[0, 1]` and `[1, 2]` share the vertex `1`. -/
private theorem shared_feasible : EdgeDisjointPathsPlanarFeasible shared := by
  have h01 : (Graph shared).Adj 0 1 := (adj_iff _ _ _).2 (by decide)
  have h12 : (Graph shared).Adj 1 2 := (adj_iff _ _ _).2 (by decide)
  refine ⟨fun j => if (j : ℕ) = 0 then ⟨0, 1, h01.toWalk⟩ else ⟨1, 2, h12.toWalk⟩,
    fun j => ?_, fun j l hjl => ?_⟩
  · fin_cases j
    · exact ⟨rfl, rfl, h01.isPath_toWalk⟩
    · exact ⟨rfl, rfl, h12.isPath_toWalk⟩
  · refine List.disjoint_left.mpr fun a ha hb => ?_
    fin_cases j <;> fin_cases l <;> simp_all

/-- `shared` is well formed, though its pairs share the vertex `1`. -/
example : WellFormed shared ∧ EdgeDisjointPathsPlanarFeasible shared ∧
    ¬ DisjointConnectingPaths.WellFormed shared :=
  ⟨⟨by decide, by decide, path_isPlanar⟩, shared_feasible,
    by unfold DisjointConnectingPaths.WellFormed; decide⟩

/-- The decision problem accepts the encoding of `once`. -/
example : edgeDisjointPathsPlanarDec (bitEncode once) = true := by
  simp [edgeDisjointPathsPlanarDec, bitDecode_bitEncode, once_wellFormed, once_feasible]

/-- It rejects the encoding of the well-formed instance `twice`. -/
example : WellFormed twice ∧ edgeDisjointPathsPlanarDec (bitEncode twice) = false :=
  ⟨twice_wellFormed, by
    simp [edgeDisjointPathsPlanarDec, bitDecode_bitEncode, twice_infeasible]⟩

/-- Malformed: the pair `(0, 0)` repeats its vertex. The one-vertex path joins it, so the
feasibility predicate alone accepts the instance. -/
example : EdgeDisjointPathsPlanarFeasible (1, [], [(0, 0)]) ∧
    ¬ WellFormed ((1, [], [(0, 0)]) : DisjointConnectingPathsInstance) :=
  ⟨⟨fun _ => ⟨0, 0, .nil⟩, fun j => by fin_cases j; exact ⟨rfl, rfl, .nil⟩,
    fun j l h => by fin_cases j; fin_cases l; exact absurd rfl h⟩,
    fun h => absurd (h.2.1 _ (List.mem_singleton_self _)).2.2 (by decide)⟩

/-- Malformed: the complete graph on six vertices is not planar. Its edge `0 - 1` joins the
pair, so the feasibility predicate alone accepts the instance. -/
example : EdgeDisjointPathsPlanarFeasible (6, k6, [(0, 1)]) ∧
    ¬ WellFormed ((6, k6, [(0, 1)]) : DisjointConnectingPathsInstance) := by
  have h01 : (Graph ((6, k6, [(0, 1)]) : DisjointConnectingPathsInstance)).Adj 0 1 :=
    (adj_iff _ _ _).2 (by decide)
  exact ⟨⟨fun _ => ⟨0, 1, h01.toWalk⟩, fun j => by
    fin_cases j; exact ⟨rfl, rfl, h01.isPath_toWalk⟩,
    fun j l h => by fin_cases j; fin_cases l; exact absurd rfl h⟩, fun h => k6_not_isPlanar h.2.2⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : edgeDisjointPathsPlanarDec [true] = false := by
  have h : bitDecode (α := DisjointConnectingPathsInstance) [true] = none := rfl
  simp [edgeDisjointPathsPlanarDec, h]

end MetaMathlibExt.Complexity.NPComplete.EdgeDisjointPathsPlanar
