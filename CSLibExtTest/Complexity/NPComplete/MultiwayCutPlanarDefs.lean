/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiwayCutPlanarDefs
import MathlibExt.Combinatorics.Graph.FiveColorTheorem
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MultiwayCut (MultiwayCutInstance MultiwayCutFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MultiwayCutInstance) :
    multiwayCutPlanarDec (bitEncode i) = true ↔ WellFormed i ∧ MultiwayCutFeasible i := by
  simp [multiwayCutPlanarDec, bitDecode_bitEncode]

open SimpleGraph (Segment)

/-- Terminals `0, 1` keep their own colors `0, 1`, so the edge is cut once and the bound `K ≥ 1`
is met. -/
private theorem edge_feasible (K : ℕ) (hK : 1 ≤ K) :
    MultiwayCutFeasible ((2, [(0, 1)], [0, 1], K) : MultiwayCutInstance) := by
  refine ⟨[0, 1], rfl, fun v hv => ?_, fun t ht => ?_, ?_⟩
  · change v < 2 at hv
    show [0, 1].getD v 0 < max [0, 1].length 1
    interval_cases v <;> decide
  · change t < 2 at ht
    interval_cases t <;> rfl
  · rintro ⟨cut, hs, hlen, -⟩
    have := hs.length_le
    simp only [List.length_cons, List.length_nil] at this hlen
    omega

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
private theorem tri_isPlanar :
    (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)]).IsPlanar := by
  refine edgeGraph_isPlanar _ (fun k => [(0, 0), (1, 0), (0, 1)].getD k (0, 0)) ?_ ?_
  · intro a ha b hb h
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

/-- The single planar edge between the terminals with bound `1`: accepted. -/
example : multiwayCutPlanarDec (bitEncode ((2, [(0, 1)], [0, 1], 1) : MultiwayCutInstance)) =
    true := by
  have hw : WellFormed ((2, [(0, 1)], [0, 1], 1) : MultiwayCutInstance) :=
    ⟨by unfold MultiwayCut.WellFormed; decide, edge_isPlanar, by decide⟩
  simp [multiwayCutPlanarDec, bitDecode_bitEncode, hw, edge_feasible 1 le_rfl]

/-- With every vertex of the planar triangle a terminal, all three edges are cut: the
well-formed bound `1` is rejected. -/
example : WellFormed ((3, [(0, 1), (1, 2), (0, 2)], [0, 1, 2], 1) : MultiwayCutInstance) ∧
    multiwayCutPlanarDec
      (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], [0, 1, 2], 1) : MultiwayCutInstance)) = false := by
  have h : ¬ MultiwayCutFeasible ((3, [(0, 1), (1, 2), (0, 2)], [0, 1, 2], 1) :
      MultiwayCutInstance) := by
    rintro ⟨assign, -, -, hterm, hno⟩
    have h0 : assign.getD 0 0 = 0 := hterm 0 (by decide)
    have h1 : assign.getD 1 0 = 1 := hterm 1 (by decide)
    have h2 : assign.getD 2 0 = 2 := hterm 2 (by decide)
    refine hno ⟨[(0, 1), (1, 2)], by decide, rfl, fun e he => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · show assign.getD 0 0 ≠ assign.getD 1 0
      rw [h0, h1]
      decide
    · show assign.getD 1 0 ≠ assign.getD 2 0
      rw [h1, h2]
      decide
  exact ⟨⟨by unfold MultiwayCut.WellFormed; decide, tri_isPlanar, by decide⟩,
    by simp [multiwayCutPlanarDec, bitDecode_bitEncode, h]⟩

/-- The bound must be positive: without terminals nothing is cut, but the bound `0` is
malformed. -/
example : MultiwayCutFeasible ((2, [(0, 1)], [], 0) : MultiwayCutInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], [], 0) : MultiwayCutInstance) := by
  refine ⟨⟨[0, 0], rfl, fun v hv => ?_, fun t ht => absurd ht (by simp), ?_⟩,
    fun h => absurd h.2.2 (by decide)⟩
  · change v < 2 at hv
    interval_cases v <;> decide
  · rintro ⟨cut, hs, hlen, hcut⟩
    rcases List.sublist_singleton.mp hs with rfl | rfl
    · simp at hlen
    · exact hcut (0, 1) (by simp) rfl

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

/-- Without terminals the complete graph on six vertices needs no cut, but it is not planar:
the decision problem rejects it. -/
example : MultiwayCutFeasible ((6, k6, [], 1) : MultiwayCutInstance) ∧
    multiwayCutPlanarDec (bitEncode ((6, k6, [], 1) : MultiwayCutInstance)) = false := by
  have h : ¬ WellFormed ((6, k6, [], 1) : MultiwayCutInstance) := fun h => k6_not_isPlanar h.2.1
  refine ⟨⟨List.replicate 6 0, rfl, fun v hv => ?_, fun t ht => absurd ht (by simp), ?_⟩,
    by simp [multiwayCutPlanarDec, bitDecode_bitEncode, h]⟩
  · change v < 6 at hv
    interval_cases v <;> decide
  · rintro ⟨cut, -, hlen, hcut⟩
    cases cut with
    | nil => simp at hlen
    | cons e rest =>
      have hz : ∀ a, (List.replicate 6 (0 : ℕ)).getD a 0 = 0 := fun a => by
        rcases a with _ | _ | _ | _ | _ | _ | a <;> simp
      exact hcut e List.mem_cons_self (by rw [hz, hz])

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : multiwayCutPlanarDec [true] = false := by
  have h : bitDecode (α := MultiwayCutInstance) [true] = none := rfl
  simp [multiwayCutPlanarDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar
