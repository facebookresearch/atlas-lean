/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PathwidthPlanarMaxDegreeThreeDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthPlanarMaxDegreeThree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs
open SimpleGraph (Segment)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PathwidthChordalGraphsInstance) :
    pathwidthPlanarMaxDegreeThreeDec (bitEncode i) = true ↔
      WellFormed i ∧ PathwidthChordalGraphsFeasible i := by
  simp [pathwidthPlanarMaxDegreeThreeDec, bitDecode_bitEncode]

/-- One bag holding every vertex is a path decomposition, so a bound `K` with `n ≤ K + 1` is
feasible. -/
private theorem feasible_of_le (i : PathwidthChordalGraphsInstance) (h : i.1 ≤ i.2.2 + 1) :
    PathwidthChordalGraphsFeasible i :=
  ⟨1, fun _ => Finset.univ, ⟨fun _ => ⟨0, Finset.mem_univ _⟩,
    fun _ _ _ => ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩,
    fun _ _ _ _ _ _ _ _ => Finset.mem_univ _⟩, fun _ => by simpa using h⟩

/-- The triangle on `0, 1, 2` with bound `K`. -/
private abbrev tri (K : ℕ) : PathwidthChordalGraphsInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

/-- The triangle's edge list spans the complete graph. -/
private theorem triEdges_top :
    Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)] = ⊤ := by
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- With bags of at most two vertices, the triangle has no path decomposition: each edge needs
a bag of its own, and the middle one of the three bags misses the vertex the other two share. -/
private theorem tri_not_feasible : ¬ PathwidthChordalGraphsFeasible (tri 1) := by
  rintro ⟨r, X, ⟨-, hE, hC⟩, hcard⟩
  have hE' : ∀ u v : Fin 3, u ≠ v → ∃ t, u ∈ X t ∧ v ∈ X t := fun u v h =>
    hE u v (by rw [show Graph (tri 1) = ⊤ from triEdges_top]; exact h)
  have big : ∀ t, (0 : Fin 3) ∈ X t → (1 : Fin 3) ∈ X t → (2 : Fin 3) ∈ X t → False := by
    intro t h0 h1 h2
    have hs : (Finset.univ : Finset (Fin 3)) ⊆ X t := by
      intro x _
      fin_cases x <;> assumption
    have := (Finset.card_le_card hs).trans (hcard t)
    simp at this
  obtain ⟨a, ha0, ha1⟩ := hE' 0 1 (by decide)
  obtain ⟨b, hb0, hb2⟩ := hE' 0 2 (by decide)
  obtain ⟨c, hc1, hc2⟩ := hE' 1 2 (by decide)
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3 <;>
    first
    | exact big b hb0 (hC 1 a b c h1 h2 ha1 hc1) hb2
    | exact big b hb0 (hC 1 c b a h2 h1 hc1 ha1) hb2
    | exact big a ha0 ha1 (hC 2 b a c h1 h3 hb2 hc2)
    | exact big a ha0 ha1 (hC 2 c a b h3 h1 hc2 hb2)
    | exact big c (hC 0 a c b h3 h2 ha0 hb0) hc1 hc2
    | exact big c (hC 0 b c a h2 h3 hb0 ha0) hc1 hc2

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

/-- The triangle drawn on `(0, 0)`, `(1, 0)` and `(0, 1)`. -/
private theorem triEdges_isPlanar :
    (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)]).IsPlanar := by
  refine edgeGraph_isPlanar _ (fun k => [(0, 0), (1, 0), (0, 1)].getD k (0, 0)) ?_ ?_
  · intro a ha b hb h
    interval_cases a <;> interval_cases b <;> first | rfl | (norm_num at h)
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, List.Pairwise.nil, and_true]
  and_intros
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp at hx hy hx' hy'
    have hz : (a, b) = (1, 0) := Prod.ext (by linarith) (by linarith)
    simp [hz]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp at hx hy hx' hy'
    have hz : (a, b) = (0, 0) := Prod.ext (by linarith) (by linarith)
    simp [hz]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp at hx hy hx' hy'
    have hz : (a, b) = (0, 1) := Prod.ext (by linarith) (by linarith)
    simp [hz]


/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : PathwidthChordalGraphsInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The degree of a vertex counts the other vertices listed with it in either orientation. -/
private theorem degree_eq (i : PathwidthChordalGraphsInstance) (v : Fin i.1)
    [Fintype ((Graph i).neighborSet v)] :
    (Graph i).degree v = (Finset.univ.filter fun w : Fin i.1 =>
      v ≠ w ∧ (((v : ℕ), (w : ℕ)) ∈ i.2.1 ∨ ((w : ℕ), (v : ℕ)) ∈ i.2.1)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [graph_adj]

open Classical in
/-- Every vertex of the triangle has degree `2`. -/
private theorem tri_degree (K : ℕ) : ∀ v, (Graph (tri K)).degree v ≤ 3 := by
  show ∀ v, (Graph (tri 0)).degree v ≤ 3
  intro v
  rw [degree_eq]
  revert v
  decide

/-- The triangle is planar with maximum degree `2` and pathwidth `2`: accepted with `K = 2`. -/
example : pathwidthPlanarMaxDegreeThreeDec (bitEncode (tri 2)) = true := by
  have hw : WellFormed (tri 2) := ⟨by decide, triEdges_isPlanar, tri_degree 2, by decide⟩
  have hf : PathwidthChordalGraphsFeasible (tri 2) := feasible_of_le _ le_rfl
  simp [pathwidthPlanarMaxDegreeThreeDec, bitDecode_bitEncode, hw, hf]

/-- The triangle is a well-formed instance, but its pathwidth exceeds `1`: rejected with
`K = 1`. -/
example : WellFormed (tri 1) ∧ pathwidthPlanarMaxDegreeThreeDec (bitEncode (tri 1)) = false :=
  ⟨⟨by decide, triEdges_isPlanar, tri_degree 1, by decide⟩,
    by simp [pathwidthPlanarMaxDegreeThreeDec, bitDecode_bitEncode, tri_not_feasible]⟩

/-- The star with centre `0` and four leaves, with bound `4`. -/
private abbrev star : PathwidthChordalGraphsInstance := (5, [(0, 1), (0, 2), (0, 3), (0, 4)], 4)

/-- The star drawn with its centre at the origin and its leaves in four directions. -/
private theorem star_isPlanar : (Graph star).IsPlanar := by
  refine edgeGraph_isPlanar _
    (fun k => [(0, 0), (1, 0), (0, 1), ((-1), 0), (0, (-1))].getD k (0, 0)) ?_ ?_
  · intro a ha b hb h
    simp only at ha hb
    interval_cases a <;> interval_cases b <;> first | rfl | (norm_num at h)
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, List.Pairwise.nil, and_true]
  and_intros <;>
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp at hx hy hx' hy'
    have hz : (a, b) = (0, 0) := Prod.ext (by linarith) (by linarith)
    simp [hz]

open Classical in
/-- The planar star is feasible with one bag, but its centre has degree `4`: the degree bound
rejects it. -/
example : (Graph star).IsPlanar ∧ PathwidthChordalGraphsFeasible star ∧
    pathwidthPlanarMaxDegreeThreeDec (bitEncode star) = false := by
  have hd : ¬ (Graph star).degree 0 ≤ 3 := by
    rw [degree_eq]
    decide
  have hw : ¬ WellFormed star := fun h => hd (h.2.2.1 0)
  exact ⟨star_isPlanar, feasible_of_le _ le_rfl,
    by simp [pathwidthPlanarMaxDegreeThreeDec, bitDecode_bitEncode, hw]⟩

open Classical in
/-- The one-vertex graph is planar of degree `0` and one bag covers it, but `K = 0` is
malformed. -/
example : PathwidthChordalGraphsFeasible ((1, [], 0) : PathwidthChordalGraphsInstance) ∧
    pathwidthPlanarMaxDegreeThreeDec (bitEncode ((1, [], 0) : PathwidthChordalGraphsInstance)) =
      false := by
  have hw : ¬ WellFormed ((1, [], 0) : PathwidthChordalGraphsInstance) := fun h =>
    absurd h.2.2.2 (by decide)
  exact ⟨feasible_of_le _ le_rfl,
    by simp [pathwidthPlanarMaxDegreeThreeDec, bitDecode_bitEncode, hw]⟩

/-- A reversed copy of an edge is malformed, although one bag covers the graph. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : PathwidthChordalGraphsInstance) ∧
    PathwidthChordalGraphsFeasible ((2, [(0, 1), (1, 0)], 1) : PathwidthChordalGraphsInstance) :=
  ⟨fun h => absurd h.1 (by decide), feasible_of_le _ le_rfl⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : pathwidthPlanarMaxDegreeThreeDec [true] = false := by
  have h : bitDecode (α := PathwidthChordalGraphsInstance) [true] = none := rfl
  simp [pathwidthPlanarMaxDegreeThreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.PathwidthPlanarMaxDegreeThree
