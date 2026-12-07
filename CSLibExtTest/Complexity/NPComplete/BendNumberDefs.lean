/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BendNumberDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.BendNumber

open RectilinearPlanarity
  (RectilinearPlanarityInstance RectilinearPlanarityFeasible Graph IsRectilinearDrawing)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : BendNumberInstance) :
    bendNumberDec (bitEncode i) = true ↔ WellFormed i ∧ BendNumberFeasible i := by
  simp [bendNumberDec, bitDecode_bitEncode]

/-- The instance is a raw list of edges; `k` bends on edge `(u, v)` replace it by a chain through
`k` new vertices numbered from `n` on. -/
example : subdivisionEdges (2, [(0, 1)], 2) [2] = [(0, 2), (2, 3), (3, 1)] ∧
    subdivisionEdges (3, [(0, 1), (1, 2)], 2) [1, 1] = [(0, 3), (3, 1), (1, 4), (4, 2)] := by
  decide

/-- With no bends the subdivision keeps every edge. -/
example : subdivisionEdges (2, [(0, 1), (1, 0)], 1) [0, 0] = [(0, 1), (1, 0)] := by decide

/-- Any graph on two vertices whose vertices are adjacent is drawn as a horizontal segment. -/
private theorem two_feasible (E : List (ℕ × ℕ))
    (hE : ∀ a b : Fin 2, (Graph (2, E)).Adj a b ↔ a ≠ b) :
    RectilinearPlanarityFeasible (2, E) := by
  refine ⟨fun v => ((v : ℕ), 0), ?_, fun _ _ _ => Or.inr rfl, ?_, ?_⟩
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  · intro v w x y hvw hxy hne
    exfalso
    apply hne
    rw [hE] at hvw hxy
    fin_cases v <;> fin_cases w <;> fin_cases x <;> fin_cases y <;> simp_all [Set.pair_comm]
  · intro v w u hvw _
    rw [hE] at hvw
    fin_cases v <;> fin_cases w <;> fin_cases u <;> simp_all

/-- One edge needs no bend. -/
private theorem edge_feasible : BendNumberFeasible (2, [(0, 1)], 1) := by
  refine ⟨[0], rfl, by decide, ?_⟩
  have e : ((2 + ([0] : List ℕ).sum, subdivisionEdges (2, [(0, 1)], 1) [0]) :
      RectilinearPlanarityInstance) = (2, [(0, 1)]) := by decide
  rw [e]
  refine two_feasible _ fun a b => ?_
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  revert a b
  decide

/-- The decision problem accepts one edge with bound `1`. -/
example : bendNumberDec (bitEncode ((2, [(0, 1)], 1) : BendNumberInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 1) : BendNumberInstance) := by
    unfold WellFormed RectilinearPlanarity.WellFormed; decide
  simp [bendNumberDec, bitDecode_bitEncode, hw, edge_feasible]

/-- A point between `c` and `q` on a horizontal line lies on the segment from `c` to `q`. -/
private theorem mem_segment_h (c p q : ℝ × ℝ) (hp : p.2 = c.2) (hq : q.2 = c.2)
    (h : (c.1 < p.1 ∧ p.1 ≤ q.1) ∨ (q.1 ≤ p.1 ∧ p.1 < c.1)) : p ∈ SimpleGraph.Segment c q := by
  have hne : q.1 - c.1 ≠ 0 := by
    intro h0; rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> linarith
  refine ⟨(p.1 - c.1) / (q.1 - c.1), ?_, ?_, by rw [div_mul_cancel₀ _ hne]; ring,
    by rw [hp, hq]; ring⟩
  · rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact div_nonneg (by linarith) (by linarith)
    · exact div_nonneg_of_nonpos (by linarith) (by linarith)
  · rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact (div_le_one (by linarith)).2 (by linarith)
    · exact (div_le_one_of_neg (by linarith)).2 (by linarith)

/-- A point between `c` and `q` on a vertical line lies on the segment from `c` to `q`. -/
private theorem mem_segment_v (c p q : ℝ × ℝ) (hp : p.1 = c.1) (hq : q.1 = c.1)
    (h : (c.2 < p.2 ∧ p.2 ≤ q.2) ∨ (q.2 ≤ p.2 ∧ p.2 < c.2)) : p ∈ SimpleGraph.Segment c q := by
  have hne : q.2 - c.2 ≠ 0 := by
    intro h0; rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> linarith
  refine ⟨(p.2 - c.2) / (q.2 - c.2), ?_, ?_, by rw [hp, hq]; ring,
    by rw [div_mul_cancel₀ _ hne]; ring⟩
  · rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact div_nonneg (by linarith) (by linarith)
    · exact div_nonneg_of_nonpos (by linarith) (by linarith)
  · rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact (div_le_one (by linarith)).2 (by linarith)
    · exact (div_le_one_of_neg (by linarith)).2 (by linarith)

/-- No rectilinear drawing has a vertex with five distinct neighbours: the five edges leave it
in only four directions, so two leave in the same direction, and the nearer neighbour then lies
on the edge to the farther one. -/
private theorem no_drawing_of_five {V : Type*} (G : SimpleGraph V) (f : V → ℝ × ℝ)
    (hf : IsRectilinearDrawing G f) (c : V) (nb : Fin 5 → V) (hnb : Function.Injective nb)
    (hadj : ∀ k, G.Adj c (nb k)) : False := by
  classical
  obtain ⟨hinj, hax, -, hon⟩ := hf
  let dir : Fin 5 → Fin 4 := fun k =>
    if (f c).2 = (f (nb k)).2 then (if (f c).1 < (f (nb k)).1 then 0 else 1)
    else (if (f c).2 < (f (nb k)).2 then 2 else 3)
  obtain ⟨k, k', hkk, hd⟩ := Fintype.exists_ne_map_eq_of_card_lt dir (by simp)
  set a := nb k
  set b := nb k'
  have ha : a ≠ c := (G.ne_of_adj (hadj k)).symm
  have hb : b ≠ c := (G.ne_of_adj (hadj k')).symm
  have hab : a ≠ b := fun h => hkk (hnb h)
  have hfa : f a ≠ f c := fun h => ha (hinj h)
  have hfb : f b ≠ f c := fun h => hb (hinj h)
  have hax_a := hax (hadj k)
  have hax_b := hax (hadj k')
  have offA : f a ∉ SimpleGraph.Segment (f c) (f b) := fun hm => by
    rcases hon a (hadj k') hm with h | h
    · exact ha h
    · exact hab h
  have offB : f b ∉ SimpleGraph.Segment (f c) (f a) := fun hm => by
    rcases hon b (hadj k) hm with h | h
    · exact hb h
    · exact hab.symm h
  simp only [dir] at hd
  by_cases ya : (f c).2 = (f a).2 <;> by_cases yb : (f c).2 = (f b).2
  · have xa : (f c).1 ≠ (f a).1 := fun h => hfa (Prod.ext h.symm ya.symm)
    have xb : (f c).1 ≠ (f b).1 := fun h => hfb (Prod.ext h.symm yb.symm)
    rw [ite_eq_left ya, ite_eq_left yb] at hd
    by_cases ra : (f c).1 < (f a).1 <;> by_cases rb : (f c).1 < (f b).1
    · rcases le_total (f a).1 (f b).1 with h | h
      · exact offA (mem_segment_h _ _ _ ya.symm yb.symm (Or.inl ⟨ra, h⟩))
      · exact offB (mem_segment_h _ _ _ yb.symm ya.symm (Or.inl ⟨rb, h⟩))
    · rw [ite_eq_left ra, ite_eq_right rb] at hd; exact absurd hd (by decide)
    · rw [ite_eq_right ra, ite_eq_left rb] at hd; exact absurd hd (by decide)
    · have ra' : (f a).1 < (f c).1 := lt_of_le_of_ne (not_lt.1 ra) (Ne.symm xa)
      have rb' : (f b).1 < (f c).1 := lt_of_le_of_ne (not_lt.1 rb) (Ne.symm xb)
      rcases le_total (f a).1 (f b).1 with h | h
      · exact offB (mem_segment_h _ _ _ yb.symm ya.symm (Or.inr ⟨h, rb'⟩))
      · exact offA (mem_segment_h _ _ _ ya.symm yb.symm (Or.inr ⟨h, ra'⟩))
  · rw [ite_eq_left ya, ite_eq_right yb] at hd
    split_ifs at hd <;> exact absurd hd (by decide)
  · rw [ite_eq_right ya, ite_eq_left yb] at hd
    split_ifs at hd <;> exact absurd hd (by decide)
  · have xa : (f c).1 = (f a).1 := hax_a.resolve_right ya
    have xb : (f c).1 = (f b).1 := hax_b.resolve_right yb
    rw [ite_eq_right ya, ite_eq_right yb] at hd
    by_cases ra : (f c).2 < (f a).2 <;> by_cases rb : (f c).2 < (f b).2
    · rcases le_total (f a).2 (f b).2 with h | h
      · exact offA (mem_segment_v _ _ _ xa.symm xb.symm (Or.inl ⟨ra, h⟩))
      · exact offB (mem_segment_v _ _ _ xb.symm xa.symm (Or.inl ⟨rb, h⟩))
    · rw [ite_eq_left ra, ite_eq_right rb] at hd; exact absurd hd (by decide)
    · rw [ite_eq_right ra, ite_eq_left rb] at hd; exact absurd hd (by decide)
    · have ra' : (f a).2 < (f c).2 := lt_of_le_of_ne (not_lt.1 ra) (Ne.symm ya)
      have rb' : (f b).2 < (f c).2 := lt_of_le_of_ne (not_lt.1 rb) (Ne.symm yb)
      rcases le_total (f a).2 (f b).2 with h | h
      · exact offB (mem_segment_v _ _ _ xb.symm xa.symm (Or.inr ⟨h, rb'⟩))
      · exact offA (mem_segment_v _ _ _ xa.symm xb.symm (Or.inr ⟨h, ra'⟩))

/-- An edge list in which vertex `0` has five distinct neighbours has no rectilinear drawing. -/
private theorem infeasible_of_five (n : ℕ) (es : List (ℕ × ℕ)) (v : Fin 5 → ℕ)
    (hv : ∀ k, 0 < v k ∧ v k < n ∧ (0, v k) ∈ es) (hinj : Function.Injective v) :
    ¬ RectilinearPlanarityFeasible (n, es) := by
  rintro ⟨f, hf⟩
  have hn : 0 < n := ((hv 0).1).trans (hv 0).2.1
  refine no_drawing_of_five _ f hf ⟨0, hn⟩ (fun k => ⟨v k, (hv k).2.1⟩)
    (fun a b h => hinj (congrArg Fin.val h)) fun k => ?_
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h => ?_, Or.inl (hv k).2.2⟩
  have := congrArg Fin.val h
  simp only at this
  have := (hv k).1
  omega

/-- The star with centre `0` and leaves `1, …, 5`, with bend bound `1`. -/
private abbrev star5 : BendNumberInstance := (6, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)], 1)

/-- The star with five leaves is a well-formed no-instance: subdividing an edge keeps the
centre's degree at `5`, and no rectilinear drawing has a vertex of degree `5`. -/
example : WellFormed star5 ∧ bendNumberDec (bitEncode star5) = false := by
  have hw : WellFormed star5 := by
    unfold WellFormed RectilinearPlanarity.WellFormed; decide
  refine ⟨hw, ?_⟩
  have hinf : ¬ BendNumberFeasible star5 := by
    rintro ⟨ks, hlen, hsum, hfeas⟩
    rcases ks with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;>
      simp at hlen
    have hs : a + (b + (c + (d + e))) ≤ 1 := by simpa using hsum
    have cases : (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0) ∨
        (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0 ∧ e = 0) ∨
        (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 0 ∧ e = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1 ∧ e = 0) ∨
        (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 1) := by omega
    rcases cases with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact infeasible_of_five _ _ ![1, 2, 3, 4, 5] (by decide) (by decide) hfeas
    · exact infeasible_of_five _ _ ![6, 2, 3, 4, 5] (by decide) (by decide) hfeas
    · exact infeasible_of_five _ _ ![1, 6, 3, 4, 5] (by decide) (by decide) hfeas
    · exact infeasible_of_five _ _ ![1, 2, 6, 4, 5] (by decide) (by decide) hfeas
    · exact infeasible_of_five _ _ ![1, 2, 3, 6, 5] (by decide) (by decide) hfeas
    · exact infeasible_of_five _ _ ![1, 2, 3, 4, 6] (by decide) (by decide) hfeas
  simp [bendNumberDec, bitDecode_bitEncode, hw, hinf]

/-- An edge listed in both directions draws the same graph, so feasibility alone holds. -/
private theorem doubled_feasible : BendNumberFeasible (2, [(0, 1), (1, 0)], 1) := by
  refine ⟨[0, 0], rfl, by decide, ?_⟩
  have e : ((2 + ([0, 0] : List ℕ).sum, subdivisionEdges (2, [(0, 1), (1, 0)], 1) [0, 0]) :
      RectilinearPlanarityInstance) = (2, [(0, 1), (1, 0)]) := by decide
  rw [e]
  refine two_feasible _ fun a b => ?_
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  revert a b
  decide

/-- Well-formedness rejects the doubled edge, and so does the decision problem. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : BendNumberInstance) ∧
    bendNumberDec (bitEncode ((2, [(0, 1), (1, 0)], 1) : BendNumberInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : BendNumberInstance) := by
    unfold WellFormed RectilinearPlanarity.WellFormed; decide
  exact ⟨hw, by simp [bendNumberDec, bitDecode_bitEncode, hw]⟩

/-- A single vertex is drawn with no edges and no bends. -/
private theorem point_feasible : BendNumberFeasible (1, [], 0) := by
  refine ⟨[], rfl, le_rfl, ?_⟩
  have e : ((1 + ([] : List ℕ).sum, subdivisionEdges (1, [], 0) []) :
      RectilinearPlanarityInstance) = (1, []) := by decide
  rw [e]
  have hno : ∀ v w : Fin 1, ¬ (Graph (1, [])).Adj v w := fun v w h => by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h
  exact ⟨fun _ => (0, 0), fun a b _ => Subsingleton.elim a b, fun v w h => absurd h (hno v w),
    fun v w _ _ h => absurd h (hno v w), fun v w _ h => absurd h (hno v w)⟩

/-- Well-formedness requires a positive bend bound, so the decision problem rejects bound `0`. -/
example : ¬ WellFormed ((1, [], 0) : BendNumberInstance) ∧
    bendNumberDec (bitEncode ((1, [], 0) : BendNumberInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 0) : BendNumberInstance) := by
    unfold WellFormed RectilinearPlanarity.WellFormed; decide
  exact ⟨hw, by simp [bendNumberDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a loop, and an endpoint out of range. -/
example : ¬ WellFormed ((2, [(1, 1)], 1) : BendNumberInstance) ∧
    ¬ WellFormed ((2, [(0, 2)], 1) : BendNumberInstance) := by
  constructor <;> (unfold WellFormed RectilinearPlanarity.WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : bendNumberDec [true] = false := by
  have h : bitDecode (α := BendNumberInstance) [true] = none := rfl
  simp [bendNumberDec, h]

end MetaMathlibExt.Complexity.NPComplete.BendNumber
