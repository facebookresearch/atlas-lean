/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphThicknessTwoDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.GraphThicknessTwo

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open GraphThickness (edgeClass GraphThicknessFeasible)
open SimpleGraph (Segment)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphThicknessTwoInstance) :
    graphThicknessTwoDec (bitEncode i) = true ↔
      GraphThickness.WellFormed (withBound i) ∧ GraphThicknessFeasible (withBound i) := by
  simp [graphThicknessTwoDec, bitDecode_bitEncode]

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

/-- A graph with no listed edges is planar. -/
private theorem nil_isPlanar (n : ℕ) : (Graph n []).IsPlanar :=
  edgeGraph_isPlanar [] (fun k => ((k : ℝ), 0)) (fun a _ b _ h => by
    simpa using congrArg Prod.fst h) List.Pairwise.nil

/-- The bound is always `2`. -/
example : withBound ((3, [(0, 1), (1, 2), (2, 0)]) : GraphThicknessTwoInstance) = (3, [(0, 1), (1,
    2), (2, 0)], 2) := rfl

/-- A self-loop gives no edge in a layer graph. -/
private theorem loop_isPlanar : (Graph 2 [(0, 0)]).IsPlanar :=
  edgeGraph_isPlanar _ (fun k => ((k : ℝ), 0)) (fun a _ b _ h => by
    simpa using congrArg Prod.fst h) (List.pairwise_singleton _ _)

/-- Putting all of the planar triangle in layer `0` and nothing in layer `1` meets the bound `2`:
the decision problem accepts. -/
example : graphThicknessTwoDec (bitEncode ((3, [(0, 1), (1, 2), (2,
    0)]) : GraphThicknessTwoInstance)) = true := by
  have hw : GraphThickness.WellFormed (withBound ((3, [(0, 1), (1, 2), (2,
      0)]) : GraphThicknessTwoInstance)) := by
    unfold GraphThickness.WellFormed withBound; decide
  have hf : GraphThicknessFeasible (withBound ((3, [(0, 1), (1, 2), (2,
      0)]) : GraphThicknessTwoInstance)) := by
    show GraphThicknessFeasible ((3, [(0, 1), (1, 2), (2, 0)],
        2) : GraphThickness.GraphThicknessInstance)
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
  simp [graphThicknessTwoDec, bitDecode_bitEncode, hw, hf]

/-- A self-loop is malformed, though its layer graphs drop it and are planar: the decision problem
rejects it. -/
example : GraphThicknessFeasible (withBound ((2, [(0, 0)]) : GraphThicknessTwoInstance)) ∧
    graphThicknessTwoDec (bitEncode ((2, [(0, 0)]) : GraphThicknessTwoInstance)) = false := by
  have hw : ¬ GraphThickness.WellFormed (withBound ((2, [(0,
      0)]) : GraphThicknessTwoInstance)) := by
    unfold GraphThickness.WellFormed withBound; decide
  have hf : GraphThicknessFeasible (withBound ((2, [(0, 0)]) : GraphThicknessTwoInstance)) := by
    show GraphThicknessFeasible ((2, [(0, 0)], 2) : GraphThickness.GraphThicknessInstance)
    refine ⟨fun _ => 0, fun c => ?_⟩
    fin_cases c
    · have : edgeClass (2, [(0, 0)], 2) (fun _ => 0) 0 = [(0, 0)] := by decide
      show (Graph 2 (edgeClass (2, [(0, 0)], 2) (fun _ => 0) 0)).IsPlanar
      rw [this]
      exact loop_isPlanar
    · have : edgeClass (2, [(0, 0)], 2) (fun _ => 0) 1 = [] := by decide
      show (Graph 2 (edgeClass (2, [(0, 0)], 2) (fun _ => 0) 1)).IsPlanar
      rw [this]
      exact nil_isPlanar 2
  exact ⟨hf, by simp [graphThicknessTwoDec, bitDecode_bitEncode, hw]⟩

/-- A reversed copy of an edge is malformed. -/
example : ¬ GraphThickness.WellFormed (withBound ((2, [(0, 1), (1,
    0)]) : GraphThicknessTwoInstance)) := by
  unfold GraphThickness.WellFormed withBound; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : graphThicknessTwoDec [true] = false := by
  have h : bitDecode (α := GraphThicknessTwoInstance) [true] = none := rfl
  simp [graphThicknessTwoDec, h]

end MetaMathlibExt.Complexity.NPComplete.GraphThicknessTwo
