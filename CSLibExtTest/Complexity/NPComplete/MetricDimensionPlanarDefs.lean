/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MetricDimensionPlanarDefs
import MathlibExt.Combinatorics.Graph.FiveColorTheorem
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.MetricDimensionPlanar

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MetricDimension
  (MetricDimensionInstance Graph MetricDimensionFeasible)
open SimpleGraph (Segment)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MetricDimensionInstance) :
    metricDimensionPlanarDec (bitEncode i) = true ↔
      WellFormed i ∧ MetricDimensionFeasible i := by
  simp [metricDimensionPlanarDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : MetricDimensionInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The single edge `0 - 1` with bound `K`. -/
private abbrev edge (K : ℕ) : MetricDimensionInstance := (2, [(0, 1)], K)

/-- The endpoints of the single edge are adjacent. -/
private theorem edge_adj (K : ℕ) : (Graph (edge K)).Adj 0 1 := by
  rw [graph_adj]; simp

/-- The single edge is connected. -/
private theorem edge_connected (K : ℕ) : (Graph (edge K)).Connected := by
  refine ⟨fun u v => ?_⟩
  fin_cases u <;> fin_cases v
  · rfl
  · exact (edge_adj K).reachable
  · exact (edge_adj K).symm.reachable
  · rfl

/-- The endpoint `0` resolves the single edge: its distances to `0` and `1` are `0` and `1`. -/
private theorem edge_feasible : MetricDimensionFeasible (edge 1) := by
  refine ⟨{0}, by simp, fun u v huv => ⟨0, by simp, ?_⟩⟩
  have h1 : (Graph (edge 1)).dist 0 1 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (edge_adj 1)
  have h1' : (Graph (edge 1)).dist 1 0 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (edge_adj 1).symm
  fin_cases u <;> fin_cases v <;> simp [h1, h1'] at huv ⊢

/-- The triangle `0 - 1 - 2 - 0` with bound `K`. -/
private abbrev tri (K : ℕ) : MetricDimensionInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

/-- Distinct vertices of the triangle are adjacent. -/
private theorem tri_adj (K : ℕ) (u v : Fin 3) (h : u ≠ v) : (Graph (tri K)).Adj u v := by
  rw [graph_adj]
  fin_cases u <;> fin_cases v <;> simp_all

/-- In the triangle, a vertex `w` with `d(u, w) ≠ d(w, v)` must be `u` or `v`: every other
vertex is at distance `1` from both. -/
private theorem tri_resolver (K : ℕ) (u v w : Fin 3)
    (h : (Graph (tri K)).dist u w ≠ (Graph (tri K)).dist w v) : w = u ∨ w = v := by
  by_contra hc
  rw [not_or] at hc
  exact h ((SimpleGraph.dist_eq_one_iff_adj.mpr (tri_adj K u w (Ne.symm hc.1))).trans
    (SimpleGraph.dist_eq_one_iff_adj.mpr (tri_adj K w v hc.2)).symm)

/-- One vertex never resolves the triangle: the pairs `{1, 2}`, `{0, 1}` and `{0, 2}` would each
need it among their own two vertices. -/
private theorem tri_not_feasible : ¬ MetricDimensionFeasible (tri 1) := by
  rintro ⟨S, hcard, hres⟩
  obtain ⟨a, ha, h1⟩ := hres 1 2 (by decide)
  obtain ⟨b, hb, h2⟩ := hres 0 1 (by decide)
  obtain ⟨c, hc, h3⟩ := hres 0 2 (by decide)
  have e1 := tri_resolver 1 1 2 a h1
  have e2 := tri_resolver 1 0 1 b h2
  have e3 := tri_resolver 1 0 2 c h3
  have hab := Finset.card_le_one.mp hcard a ha b hb
  have hac := Finset.card_le_one.mp hcard a ha c hc
  subst hab hac
  rcases e1 with rfl | rfl <;> rcases e2 with h | h <;> simp_all

/-- In a connected graph every vertex resolves each pair it belongs to: it is at distance `0`
from itself and at a positive distance from any other vertex. So the whole vertex set
resolves, and the bound `n` is feasible. -/
private theorem feasible_univ (i : MetricDimensionInstance) (hc : (Graph i).Connected)
    (h : i.1 ≤ i.2.2) : MetricDimensionFeasible i :=
  ⟨Finset.univ, by simpa using h, fun u v huv => ⟨u, Finset.mem_univ _, by
    rw [SimpleGraph.dist_self]
    exact fun h0 => huv ((hc.preconnected u v).dist_eq_zero_iff.mp h0.symm)⟩⟩

/-- A graph whose distinct vertices are all adjacent is connected. -/
private theorem connected_of_complete (i : MetricDimensionInstance) [Nonempty (Fin i.1)]
    (h : ∀ u v : Fin i.1, u ≠ v → (Graph i).Adj u v) : (Graph i).Connected :=
  ⟨fun u v => if huv : u = v then huv ▸ .refl _ else (h u v huv).reachable⟩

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

/-- The single edge `0 - 1` is planar. -/
private theorem edge_isPlanar : (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).IsPlanar :=
  edgeGraph_isPlanar _ (fun k => ((k : ℝ), 0))
    (fun a _ b _ h => by simpa using congrArg Prod.fst h) (by simp)

/-- The triangle drawn on `(0, 0)`, `(1, 0)` and `(0, 1)`. -/
private theorem tri_isPlanar (K : ℕ) : (Graph (tri K)).IsPlanar := by
  refine edgeGraph_isPlanar _ (fun k => [(0, 0), (1, 0), (0, 1)].getD k (0, 0)) ?_ ?_
  · intro a ha b hb h
    simp only at ha hb
    interval_cases a <;> interval_cases b <;> first | rfl | (norm_num at h)
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, List.Pairwise.nil, and_true]
  and_intros
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (1, 0) := Prod.ext (by linarith) (by linarith)
    simp [hz]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (0, 0) := Prod.ext (by linarith) (by linarith)
    simp [hz]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (0, 1) := Prod.ext (by linarith) (by linarith)
    simp [hz]

/-- The single edge is planar and resolved by one vertex: the decision problem accepts the bound
`1`. -/
example : metricDimensionPlanarDec (bitEncode (edge 1)) = true := by
  have hw : WellFormed (edge 1) :=
    ⟨⟨by decide, edge_connected 1, by decide, by decide⟩, edge_isPlanar⟩
  simp [metricDimensionPlanarDec, bitDecode_bitEncode, hw, edge_feasible]

/-- The triangle is planar, but no single vertex resolves it: the well-formed bound `1` is
rejected. -/
example : WellFormed (tri 1) ∧ metricDimensionPlanarDec (bitEncode (tri 1)) = false := by
  have hc : (Graph (tri 1)).Connected := connected_of_complete _ (tri_adj 1)
  exact ⟨⟨⟨by decide, hc, by decide, by decide⟩, tri_isPlanar 1⟩,
    by simp [metricDimensionPlanarDec, bitDecode_bitEncode, tri_not_feasible]⟩

/-- The parent clauses still apply: a positive bound is required. -/
example : ¬ WellFormed ((1, [], 0) : MetricDimensionInstance) := fun h =>
  absurd h.1.2.2.1 (by decide)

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

/-- The complete graph on six vertices is connected and resolved by all six vertices, but it is
not planar: the decision problem rejects it. -/
example : MetricDimension.WellFormed ((6, k6, 6) : MetricDimensionInstance) ∧
    MetricDimensionFeasible ((6, k6, 6) : MetricDimensionInstance) ∧
    metricDimensionPlanarDec (bitEncode ((6, k6, 6) : MetricDimensionInstance)) = false := by
  have hadj : ∀ u v : Fin 6, u ≠ v → (Graph ((6, k6, 6) : MetricDimensionInstance)).Adj u v :=
    fun u v huv => by
      change (Cslib.Complexity.Karp.edgeGraph 6 k6).Adj u v
      rw [k6_graph]
      exact huv
  have hc := connected_of_complete ((6, k6, 6) : MetricDimensionInstance) hadj
  have h : ¬ WellFormed ((6, k6, 6) : MetricDimensionInstance) := fun h => k6_not_isPlanar h.2
  exact ⟨⟨by decide, hc, by decide, by decide⟩, feasible_univ _ hc le_rfl,
    by simp [metricDimensionPlanarDec, bitDecode_bitEncode, h]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : metricDimensionPlanarDec [true] = false := by
  have h : bitDecode (α := MetricDimensionInstance) [true] = none := rfl
  simp [metricDimensionPlanarDec, h]

end MetaMathlibExt.Complexity.NPComplete.MetricDimensionPlanar
