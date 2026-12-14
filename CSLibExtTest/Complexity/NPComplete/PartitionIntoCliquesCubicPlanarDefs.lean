/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanarDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanar

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open PartitionIntoCliques (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PartitionIntoCliquesInstance) :
    partitionIntoCliquesCubicPlanarDec (bitEncode i) = true ↔
      WellFormed i ∧ PartitionIntoCliquesFeasible i := by
  simp [partitionIntoCliquesCubicPlanarDec, bitDecode_bitEncode]

open SimpleGraph (Segment)

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : PartitionIntoCliquesInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- A graph whose distinct vertices are all adjacent is a single clique. -/
private theorem feasible_one (i : PartitionIntoCliquesInstance)
    (h : ∀ u v : Fin i.1, u ≠ v → (Graph i).Adj u v) (hK : 1 ≤ i.2.2) :
    PartitionIntoCliquesFeasible i :=
  ⟨1, hK, fun _ => 0, fun _ x _ y _ hxy => h x y hxy⟩

/-- With at most one clique, two distinct non-adjacent vertices cannot both be covered. -/
private theorem not_feasible_one (i : PartitionIntoCliquesInstance) (hK : i.2.2 ≤ 1)
    (u v : Fin i.1) (huv : u ≠ v) (hn : ¬ (Graph i).Adj u v) :
    ¬ PartitionIntoCliquesFeasible i := by
  rintro ⟨k, hk, c, hc⟩
  have e : c v = c u := Fin.ext (by have := (c u).isLt; have := (c v).isLt; omega)
  exact hn (hc (c u) (show c u = c u from rfl) (show c v = c u from e) huv)

/-- The triangle `0 - 1 - 2 - 0` with bound `K`. -/
private abbrev tri (K : ℕ) : PartitionIntoCliquesInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

/-- Distinct vertices of the triangle are adjacent. -/
private theorem tri_adj (K : ℕ) (u v : Fin 3) (h : u ≠ v) : (Graph (tri K)).Adj u v := by
  rw [graph_adj]
  fin_cases u <;> fin_cases v <;> simp_all

/-- The path `0 - 1 - 2` with bound `K`. -/
private abbrev p3 (K : ℕ) : PartitionIntoCliquesInstance := (3, [(0, 1), (1, 2)], K)

/-- The ends of the path are not adjacent, so one clique does not cover it. -/
private theorem p3_not_feasible : ¬ PartitionIntoCliquesFeasible (p3 1) :=
  not_feasible_one _ le_rfl 0 2 (by decide) (by rw [graph_adj]; decide)

/-- The claw with centre `0` and leaves `1, 2, 3`, with bound `K`. -/
private abbrev claw (K : ℕ) : PartitionIntoCliquesInstance := (4, [(0, 1), (0, 2), (0, 3)], K)

/-- The claw is covered by the cliques `{0, 1}`, `{2}` and `{3}`. -/
private theorem claw_feasible : PartitionIntoCliquesFeasible (claw 3) := by
  refine ⟨3, le_rfl, fun v => if (v : ℕ) = 0 then 0 else ⟨(v : ℕ) - 1,
      by have h : (v : ℕ) < 4 := v.isLt; omega⟩,
    fun j x hx y hy hxy => ?_⟩
  simp only [Set.mem_ofPred_eq] at hx hy
  rw [graph_adj]
  fin_cases x <;> fin_cases y <;> fin_cases j <;> simp_all

/-- The degree of a vertex of an edge-list graph counts the other vertices it is listed with. -/
private theorem degree_edgeGraph (n : ℕ) (es : List (ℕ × ℕ)) (v : Fin n)
    [Fintype ((Cslib.Complexity.Karp.edgeGraph n es).neighborSet v)] :
    (Cslib.Complexity.Karp.edgeGraph n es).degree v = (Finset.univ.filter fun w : Fin n =>
      v ≠ w ∧ (((v : ℕ), (w : ℕ)) ∈ es ∨ ((w : ℕ), (v : ℕ)) ∈ es)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [SimpleGraph.mem_neighborFinset]
  simp [Cslib.Complexity.Karp.edgeGraph]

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

/-- Closes a goal about where two drawn segments meet: they are disjoint, or they meet in a
common endpoint. -/
local macro "seg_close" : tactic => `(tactic| first
  | (exfalso; linarith)
  | (refine ⟨?_, ?_⟩ <;> first
      | (left; exact ⟨by linarith, by linarith⟩)
      | (right; exact ⟨by linarith, by linarith⟩)))

/-- The complete graph on four vertices drawn as a triangle with a vertex inside. -/
private theorem k4_isPlanar : (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (0, 2), (0, 3), (1, 2),
    (1, 3), (2, 3)]).IsPlanar :=
  edgeGraph_isPlanar _ (fun k => [(0, 0), (4, 0), (0, 4), (1, 1)].getD k (0, 0))
    (by
      intro a ha b hb h
      interval_cases a <;> interval_cases b <;> first | rfl | (norm_num at h))
    (by
      simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, List.Pairwise.nil, and_true]
      and_intros <;> rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩ <;>
        simp at hx hy hx' hy' ⊢ <;>
        seg_close)

/-- The prism drawn as a triangle inside a triangle, with corresponding corners joined. -/
private theorem prism_isPlanar : (Cslib.Complexity.Karp.edgeGraph 6 [(0, 1), (1, 2), (0, 2), (3,
    4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]).IsPlanar :=
  edgeGraph_isPlanar _ (fun k => [(0, 0), (6, 0), (0, 6), (1, 1), (3, 1), (1, 3)].getD k (0, 0))
    (by
      intro a ha b hb h
      interval_cases a <;> interval_cases b <;> first | rfl | (norm_num at h))
    (by
      simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, List.Pairwise.nil, and_true]
      and_intros <;> rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩ <;>
        simp at hx hy hx' hy' ⊢ <;>
        seg_close)

/-- The complete graph on four vertices with bound `K`. -/
private abbrev k4 (K : ℕ) : PartitionIntoCliquesInstance := (4, [(0, 1), (0, 2), (0, 3), (1, 2),
    (1, 3), (2, 3)], K)

/-- The prism: triangles `0 - 1 - 2` and `3 - 4 - 5` joined by `0 - 3`, `1 - 4`, `2 - 5`. -/
private abbrev prism (K : ℕ) : PartitionIntoCliquesInstance := (6, [(0, 1), (1, 2), (0, 2), (3, 4),
    (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)], K)

open Classical in
/-- `K₄` is planar and cubic, and one clique: accepted with bound `1`. -/
example : partitionIntoCliquesCubicPlanarDec (bitEncode (k4 1)) = true := by
  have hadj : ∀ u v : Fin 4, u ≠ v → (Graph (k4 1)).Adj u v := fun u v huv => by
    rw [graph_adj]
    fin_cases u <;> fin_cases v <;> simp_all
  have hw : WellFormed (k4 1) := by
    refine ⟨by unfold PartitionIntoCliques.WellFormed; decide, k4_isPlanar, fun v => ?_⟩
    rw [Graph, degree_edgeGraph]
    revert v
    decide
  simp [partitionIntoCliquesCubicPlanarDec, bitDecode_bitEncode, hw,
    feasible_one (k4 1) hadj le_rfl]

open Classical in
/-- The prism is planar and cubic, but `0` and `4` are not adjacent: the well-formed bound `1`
is rejected. -/
example : WellFormed (prism 1) ∧
    partitionIntoCliquesCubicPlanarDec (bitEncode (prism 1)) = false := by
  have hw : WellFormed (prism 1) := by
    refine ⟨by unfold PartitionIntoCliques.WellFormed; decide, prism_isPlanar, fun v => ?_⟩
    rw [Graph, degree_edgeGraph]
    revert v
    decide
  have hf : ¬ PartitionIntoCliquesFeasible (prism 1) :=
    not_feasible_one _ le_rfl 0 4 (by decide) (by rw [graph_adj]; decide)
  exact ⟨hw, by simp [partitionIntoCliquesCubicPlanarDec, bitDecode_bitEncode, hf]⟩

/-- The prism is covered by its two triangles. -/
example : PartitionIntoCliquesFeasible (prism 2) := by
  refine ⟨2, le_rfl, fun v => if (v : ℕ) < 3 then 0 else 1, fun j x hx y hy hxy => ?_⟩
  simp only [Set.mem_ofPred_eq] at hx hy
  rw [graph_adj]
  fin_cases x <;> fin_cases y <;> fin_cases j <;> simp_all

open Classical in
/-- The triangle is planar and one clique, but its degree is `2`, not `3`: rejected. -/
example : PartitionIntoCliquesFeasible (tri 1) ∧
    partitionIntoCliquesCubicPlanarDec (bitEncode (tri 1)) = false := by
  have h : ¬ WellFormed (tri 1) := by
    rintro ⟨-, -, hreg⟩
    have := hreg 0
    rw [Graph, degree_edgeGraph] at this
    revert this
    decide
  exact ⟨feasible_one (tri 1) (tri_adj 1) le_rfl,
    by simp [partitionIntoCliquesCubicPlanarDec, bitDecode_bitEncode, h]⟩

/-- The bound may not exceed the number of vertices. -/
example : ¬ PartitionIntoCliques.WellFormed (tri 4) := fun h => absurd h.2.2 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : partitionIntoCliquesCubicPlanarDec [true] = false := by
  have h : bitDecode (α := PartitionIntoCliquesInstance) [true] = none := rfl
  simp [partitionIntoCliquesCubicPlanarDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanar
