/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphThicknessDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.GraphThickness

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open SimpleGraph (Segment)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphThicknessInstance) :
    graphThicknessDec (bitEncode i) = true ↔ WellFormed i ∧ GraphThicknessFeasible i := by
  simp [graphThicknessDec, bitDecode_bitEncode]

/-- The graph on `Fin n` of a list of pairs. -/
private abbrev Graph (n : ℕ) (es : List (ℕ × ℕ)) : SimpleGraph (Fin n) :=
  Cslib.Complexity.Karp.edgeGraph n es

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
private theorem triangle_isPlanar : (Graph 3 [(0, 1), (1, 2), (2, 0)]).IsPlanar := by
  refine edgeGraph_isPlanar _ (fun k => [(0, 0), (1, 0), (0, 1)].getD k (0, 0)) ?_ ?_
  · intro a ha b hb h
    interval_cases a <;> interval_cases b <;> first | rfl | (norm_num at h)
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, List.Pairwise.nil, and_true]
  and_intros
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (1, 0) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (0, 0) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy hx' hy'
    have hz : (a, b) = (0, 1) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]

/-- The single edge `0 1`, drawn with the vertices on a line. -/
private theorem edge_isPlanar : (Graph 3 [(0, 1)]).IsPlanar :=
  edgeGraph_isPlanar _ (fun k => ((k : ℝ), 0)) (fun a _ b _ h => by
    simpa using congrArg Prod.fst h) (List.pairwise_singleton _ _)

/-- The self-loop `0 0` gives no edge; the vertices are drawn on a line. -/
private theorem loop_isPlanar : (Graph 2 [(0, 0)]).IsPlanar :=
  edgeGraph_isPlanar _ (fun k => ((k : ℝ), 0)) (fun a _ b _ h => by
    simpa using congrArg Prod.fst h) (List.pairwise_singleton _ _)

/-- The out-of-range pair `0 5` gives no edge; the vertices are drawn on a line. -/
private theorem outOfRange_isPlanar : (Graph 2 [(0, 5)]).IsPlanar :=
  edgeGraph_isPlanar _ (fun k => ((k : ℝ), 0)) (fun a _ b _ h => by
    simpa using congrArg Prod.fst h) (List.pairwise_singleton _ _)

/-- A graph with no listed edges is planar. -/
private theorem nil_isPlanar (n : ℕ) : (Graph n []).IsPlanar :=
  edgeGraph_isPlanar [] (fun k => ((k : ℝ), 0)) (fun a _ b _ h => by
    simpa using congrArg Prod.fst h) List.Pairwise.nil

/-- The classes of an assignment of the triangle's three edges: positions `0` and `2` in class
`0`, position `1` in class `1`. -/
example : edgeClass (3, [(0, 1), (1, 2), (2, 0)], 2) ![0, 1, 0] 0 = [(0, 1), (2, 0)] ∧
    edgeClass (3, [(0, 1), (1, 2), (2, 0)], 2) ![0, 1, 0] 1 = [(1, 2)] := by
  decide

/-- The triangle is planar, so one layer holds all of it: the decision problem accepts the bound
`1`. -/
example : graphThicknessDec (bitEncode ((3, [(0, 1), (1, 2), (2, 0)],
    1) : GraphThicknessInstance)) = true := by
  have hw : WellFormed ((3, [(0, 1), (1, 2), (2, 0)], 1) : GraphThicknessInstance) :=
      by unfold WellFormed; decide
  have hf : GraphThicknessFeasible ((3, [(0, 1), (1, 2), (2, 0)], 1) : GraphThicknessInstance) := by
    refine ⟨fun _ => 0, fun c => ?_⟩
    have : edgeClass (3, [(0, 1), (1, 2), (2, 0)], 1) (fun _ => 0) c = [(0, 1), (1, 2), (2,
        0)] := by
      revert c
      decide
    rw [this]
    exact triangle_isPlanar
  simp [graphThicknessDec, bitDecode_bitEncode, hw, hf]

/-- With bound `2` every edge can go to layer `0` and layer `1` stays empty; an empty layer is
planar, so the decision problem accepts. -/
example : graphThicknessDec (bitEncode ((3, [(0, 1), (1, 2), (2, 0)],
    2) : GraphThicknessInstance)) = true := by
  have hw : WellFormed ((3, [(0, 1), (1, 2), (2, 0)], 2) : GraphThicknessInstance) :=
      by unfold WellFormed; decide
  have hf : GraphThicknessFeasible ((3, [(0, 1), (1, 2), (2, 0)], 2) : GraphThicknessInstance) := by
    refine ⟨fun _ => 0, fun c => ?_⟩
    fin_cases c
    · have : edgeClass (3, [(0, 1), (1, 2), (2, 0)], 2) (fun _ => 0) 0 = [(0, 1), (1, 2), (2,
        0)] := by decide
      show (Graph 3 (edgeClass (3, [(0, 1), (1, 2), (2, 0)], 2) (fun _ => 0) 0)).IsPlanar
      rw [this]
      exact triangle_isPlanar
    · have : edgeClass (3, [(0, 1), (1, 2), (2, 0)], 2) (fun _ => 0) 1 = [] := by decide
      show (Graph 3 (edgeClass (3, [(0, 1), (1, 2), (2, 0)], 2) (fun _ => 0) 1)).IsPlanar
      rw [this]
      exact nil_isPlanar 3
  simp [graphThicknessDec, bitDecode_bitEncode, hw, hf]

/-- With no edges and no layers there is nothing to assign, so the instance is feasible, but the
bound must be positive. -/
example : GraphThicknessFeasible ((1, [], 0) : GraphThicknessInstance) ∧ ¬ WellFormed ((1, [],
    0) : GraphThicknessInstance) :=
  ⟨⟨fun e => e.elim0, fun c => c.elim0⟩, fun h => absurd h.2 (by decide)⟩

/-- An edge cannot be assigned to one of zero layers, so the bound `0` is infeasible as soon as
there is an edge. -/
example : ¬ GraphThicknessFeasible ((2, [(0, 1)], 0) : GraphThicknessInstance) := fun ⟨f,
    _⟩ => (f 0).elim0

/-- A repeated pair is malformed, though its layer graph has the single edge `0 1` and is planar:
the decision problem rejects it. -/
example : GraphThicknessFeasible ((3, [(0, 1), (0, 1)], 1) : GraphThicknessInstance) ∧
    graphThicknessDec (bitEncode ((3, [(0, 1), (0, 1)], 1) : GraphThicknessInstance)) = false := by
  have hw : ¬ WellFormed ((3, [(0, 1), (0, 1)], 1) : GraphThicknessInstance) :=
      by unfold WellFormed; decide
  have hf : GraphThicknessFeasible ((3, [(0, 1), (0, 1)], 1) : GraphThicknessInstance) := by
    refine ⟨fun _ => 0, fun c => ?_⟩
    have : edgeClass (3, [(0, 1), (0, 1)], 1) (fun _ => 0) c = [(0, 1), (0, 1)] := by
      revert c
      decide
    have hg : Graph 3 [(0, 1), (0, 1)] = Graph 3 [(0, 1)] := by
      ext u v
      simp [Cslib.Complexity.Karp.edgeGraph]
    rw [this]
    show (Graph 3 [(0, 1), (0, 1)]).IsPlanar
    rw [hg]
    exact edge_isPlanar
  exact ⟨hf, by simp [graphThicknessDec, bitDecode_bitEncode, hw]⟩

/-- A self-loop is malformed, though its layer graph drops it and is planar: the decision problem
rejects it. -/
example : GraphThicknessFeasible ((2, [(0, 0)], 1) : GraphThicknessInstance) ∧
    graphThicknessDec (bitEncode ((2, [(0, 0)], 1) : GraphThicknessInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 0)], 1) : GraphThicknessInstance) := by unfold WellFormed; decide
  have hf : GraphThicknessFeasible ((2, [(0, 0)], 1) : GraphThicknessInstance) := by
    refine ⟨fun _ => 0, fun c => ?_⟩
    have : edgeClass (2, [(0, 0)], 1) (fun _ => 0) c = [(0, 0)] := by
      revert c
      decide
    rw [this]
    exact loop_isPlanar
  exact ⟨hf, by simp [graphThicknessDec, bitDecode_bitEncode, hw]⟩

/-- An endpoint outside the vertex range is malformed, though its layer graph drops the pair and
is planar: the decision problem rejects it. -/
example : GraphThicknessFeasible ((2, [(0, 5)], 1) : GraphThicknessInstance) ∧
    graphThicknessDec (bitEncode ((2, [(0, 5)], 1) : GraphThicknessInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 5)], 1) : GraphThicknessInstance) := by unfold WellFormed; decide
  have hf : GraphThicknessFeasible ((2, [(0, 5)], 1) : GraphThicknessInstance) := by
    refine ⟨fun _ => 0, fun c => ?_⟩
    have : edgeClass (2, [(0, 5)], 1) (fun _ => 0) c = [(0, 5)] := by
      revert c
      decide
    rw [this]
    exact outOfRange_isPlanar
  exact ⟨hf, by simp [graphThicknessDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : graphThicknessDec [true] = false := by
  have h : bitDecode (α := GraphThicknessInstance) [true] = none := rfl
  simp [graphThicknessDec, h]

end MetaMathlibExt.Complexity.NPComplete.GraphThickness
