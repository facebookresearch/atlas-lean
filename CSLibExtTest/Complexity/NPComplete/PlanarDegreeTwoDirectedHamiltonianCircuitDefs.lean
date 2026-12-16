/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PlanarDegreeTwoDirectedHamiltonianCircuitDefs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.PlanarDegreeTwoDirectedHamiltonianCircuit

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PlanarDegreeTwoDirectedHamiltonianCircuitInstance) :
    planarDegreeTwoDirectedHamiltonianCircuitDec (bitEncode i) = true ↔
      WellFormed i ∧ PlanarDegreeTwoDirectedHamiltonianCircuitFeasible i := by
  simp [planarDegreeTwoDirectedHamiltonianCircuitDec, bitDecode_bitEncode]

open SimpleGraph (Segment)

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

/-- A triangle drawn on `(0, 0)`, `(1, 0)` and `(0, 1)`, with its arcs listed in any order. -/
private theorem tri_isPlanar (es : List (ℕ × ℕ)) (hes : es = [(0, 1), (1, 2), (2, 0)] ∨
    es = [(0, 1), (1, 2), (0, 2)]) : (Cslib.Complexity.Karp.edgeGraph 3 es).IsPlanar := by
  refine edgeGraph_isPlanar _ (fun k => [(0, 0), (1, 0), (0, 1)].getD k (0, 0)) ?_ ?_
  · intro a ha b hb h
    interval_cases a <;> interval_cases b <;> first | rfl | (norm_num at h)
  rcases hes with rfl | rfl <;>
  · simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, List.Pairwise.nil, and_true]
    and_intros <;> rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩ <;>
      simp at hx hy hx' hy' ⊢ <;>
      seg_close

/-- The directed triangle `0 → 1 → 2 → 0`. -/
private abbrev dtri : PlanarDegreeTwoDirectedHamiltonianCircuitInstance := (3, [(0, 1), (1, 2), (2,
    0)])

/-- The directed triangle is planar, every vertex has one arc in and one out, and the order
`0, 1, 2` closes up: accepted. -/
example : planarDegreeTwoDirectedHamiltonianCircuitDec (bitEncode dtri) = true := by
  have hw : WellFormed dtri :=
    ⟨by unfold HamiltonianCycleDirected.WellFormed; decide, tri_isPlanar _ (Or.inl rfl),
      by decide⟩
  have hf : PlanarDegreeTwoDirectedHamiltonianCircuitFeasible dtri :=
    ⟨[0, 1, 2], by decide, rfl, by decide, by decide⟩
  simp [planarDegreeTwoDirectedHamiltonianCircuitDec, bitDecode_bitEncode, hw, hf]

/-- A cycle through three vertices is one of their six orders. -/
private theorem perm3 (c : List ℕ) (hn : c.Nodup) (hl : c.length = 3) (hm : ∀ v < 3, v ∈ c) :
    c ∈ [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩ <;> simp at hl
  have h0 := hm 0 (by decide)
  have h1 := hm 1 (by decide)
  have h2 := hm 2 (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1 h2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  rcases h0 with rfl | rfl | rfl <;> rcases h1 with h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 | h2 <;> subst_vars <;> simp_all

/-- The transitive triangle is planar with small degrees, but no arc leaves `2`, so no order
closes up: the well-formed instance is rejected. -/
example :
    WellFormed ((3, [(0, 1), (1, 2), (0, 2)]) : PlanarDegreeTwoDirectedHamiltonianCircuitInstance) ∧
    planarDegreeTwoDirectedHamiltonianCircuitDec
      (bitEncode ((3, [(0, 1), (1, 2), (0,
          2)]) : PlanarDegreeTwoDirectedHamiltonianCircuitInstance)) = false := by
  have h : ¬ PlanarDegreeTwoDirectedHamiltonianCircuitFeasible
      ((3, [(0, 1), (1, 2), (0, 2)]) : PlanarDegreeTwoDirectedHamiltonianCircuitInstance) := by
    rintro ⟨c, hn, hl, hm, hadj⟩
    have key : ∀ p ∈ [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]],
        ∃ j < 3, HamiltonianCycleDirected.DAdj [(0, 1), (1, 2), (0, 2)] (p.getD j 0)
          (p.getD ((j + 1) % 3) 0) = false := by
      decide
    obtain ⟨j, hj, hf⟩ := key c (perm3 c hn hl hm)
    have := hadj j hj
    simp_all
  exact ⟨⟨by unfold HamiltonianCycleDirected.WellFormed; decide, tri_isPlanar _ (Or.inr rfl),
      by decide⟩, by simp [planarDegreeTwoDirectedHamiltonianCircuitDec, bitDecode_bitEncode, h]⟩

/-- Vertex `0` with three outgoing arcs is malformed, although `0, 1, 2, 3` is a directed
Hamiltonian cycle. -/
example : PlanarDegreeTwoDirectedHamiltonianCircuitFeasible
      ((4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (0,
          3)]) : PlanarDegreeTwoDirectedHamiltonianCircuitInstance) ∧
    ¬ WellFormed ((4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (0,
        3)]) : PlanarDegreeTwoDirectedHamiltonianCircuitInstance) :=
  ⟨⟨[0, 1, 2, 3], by decide, rfl, by decide, by decide⟩,
    fun h => absurd (h.2.2 0 (by decide)).2 (by decide)⟩

/-- The parent's conditions still apply: a loop is malformed. -/
example :
    ¬ WellFormed ((1, [(0, 0)]) : PlanarDegreeTwoDirectedHamiltonianCircuitInstance) := fun h =>
  absurd h.1 (by unfold HamiltonianCycleDirected.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : planarDegreeTwoDirectedHamiltonianCircuitDec [true] = false := by
  have h : bitDecode (α := PlanarDegreeTwoDirectedHamiltonianCircuitInstance) [true] = none := rfl
  simp [planarDegreeTwoDirectedHamiltonianCircuitDec, h]

end MetaMathlibExt.Complexity.NPComplete.PlanarDegreeTwoDirectedHamiltonianCircuit
