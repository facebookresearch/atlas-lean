/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphsDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletion
  (IntervalGraphCompletionInstance Graph IntervalGraphCompletionFeasible IsIntervalGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : IntervalGraphCompletionInstance) :
    intervalGraphCompletionLineGraphsDec (bitEncode i) = true ↔
      WellFormed i ∧ IntervalGraphCompletionFeasible i := by
  simp [intervalGraphCompletionLineGraphsDec, bitDecode_bitEncode]

private theorem adj_iff (i : IntervalGraphCompletionInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

private instance (i : IntervalGraphCompletionInstance) : DecidableRel (Graph i).Adj :=
  fun u v => decidable_of_iff _ (adj_iff i u v).symm

/-- Two closed intervals meet exactly when each starts before the other ends. -/
private theorem icc_meet {a b c d : ℝ} :
    (Set.Icc a b ∩ Set.Icc c d).Nonempty ↔ a ≤ d ∧ c ≤ b ∧ a ≤ b ∧ c ≤ d := by
  rw [Set.Icc_inter_Icc, Set.nonempty_Icc, max_le_iff, le_min_iff, le_min_iff]
  tauto

/-- Integer intervals `[L v, R v]` whose pairwise meetings match the adjacency of `H` make `H` an
interval graph. -/
private theorem interval_of {n : ℕ} (H : SimpleGraph (Fin n)) (L R : Fin n → ℤ)
    (hLR : ∀ v, L v ≤ R v)
    (h : ∀ u v, u ≠ v → (H.Adj u v ↔ L u ≤ R v ∧ L v ≤ R u)) : IsIntervalGraph H := by
  refine ⟨fun v => (L v : ℝ), fun v => (R v : ℝ), fun v => ?_, fun u v huv => ?_⟩
  · simp only [Int.cast_le]
    exact hLR v
  · rw [h u v huv, icc_meet]
    simp only [Int.cast_le]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, hLR u, hLR v⟩, fun ⟨h1, h2, _, _⟩ => ⟨h1, h2⟩⟩

/-- An interval graph has no induced 4-cycle `a - b - c - d - a`: if the interval of `a` lies left
of that of `c`, the intervals of `b` and `d` both cover the gap between them, so they meet. -/
private theorem no_induced_c4 {n : ℕ} {H : SimpleGraph (Fin n)} (hI : IsIntervalGraph H)
    {a b c d : Fin n} (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d) (hda : H.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) (nac : ¬ H.Adj a c) (nbd : ¬ H.Adj b d) : False := by
  obtain ⟨l, r, hlr, hiff⟩ := hI
  obtain ⟨e1, e1', -, -⟩ := icc_meet.1 ((hiff a b hab.ne).1 hab)
  obtain ⟨e2, e2', -, -⟩ := icc_meet.1 ((hiff b c hbc.ne).1 hbc)
  obtain ⟨e3, e3', -, -⟩ := icc_meet.1 ((hiff c d hcd.ne).1 hcd)
  obtain ⟨e4, e4', -, -⟩ := icc_meet.1 ((hiff d a hda.ne).1 hda)
  have h5 : r c < l a ∨ r a < l c := by
    by_contra h
    simp only [not_or, not_lt] at h
    exact nac ((hiff a c hac).2 (icc_meet.2 ⟨h.1, h.2, hlr a, hlr c⟩))
  have h6 : r d < l b ∨ r b < l d := by
    by_contra h
    simp only [not_or, not_lt] at h
    exact nbd ((hiff b d hbd).2 (icc_meet.2 ⟨h.1, h.2, hlr b, hlr d⟩))
  rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6 <;> linarith

/-- An injective map from the vertices of `G` onto the edges of `H` under which adjacency is
sharing an endpoint makes `G` the line graph of `H`. -/
private theorem isLineGraph_of {n k : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin k))
    (f : Fin n → Sym2 (Fin k)) (hf : ∀ i, f i ∈ H.edgeSet) (hinj : Function.Injective f)
    (hsurj : ∀ e ∈ H.edgeSet, ∃ i, f i = e)
    (hadj : ∀ i j, G.Adj i j ↔ i ≠ j ∧ ∃ v, v ∈ f i ∧ v ∈ f j) :
    MetaMathlibExt.SimpleGraph.IsLineGraph G := by
  have hbij : Function.Bijective fun i => (⟨f i, hf i⟩ : H.edgeSet) := by
    refine ⟨fun i j h => hinj (congrArg Subtype.val h), ?_⟩
    rintro ⟨e, he⟩
    obtain ⟨i, rfl⟩ := hsurj e he
    exact ⟨i, rfl⟩
  refine ⟨k, H, ⟨⟨Equiv.ofBijective _ hbij, fun {i j} => ?_⟩⟩⟩
  simp only [Equiv.ofBijective_apply, SimpleGraph.lineGraph_adj_iff_exists, ne_eq,
    Subtype.mk.injEq, hadj, hinj.eq_iff]

/-- The path `0 - 1 - 2` with bound `K = 1`. -/
private abbrev p3 : IntervalGraphCompletionInstance :=
  (3, [(0, 1), (1, 2)], 1)

/-- The path `0 - 1 - 2 - 3`, whose line graph is `p3`. -/
private abbrev p4 : IntervalGraphCompletionInstance :=
  (4, [(0, 1), (1, 2), (2, 3)], 1)

/-- Two disjoint 4-cycles `0, 1, 2, 3` and `4, 5, 6, 7` with bound `K = 1`. -/
private abbrev twoC4 : IntervalGraphCompletionInstance :=
  (8, [(0, 1), (1, 2), (2, 3), (0, 3), (4, 5), (5, 6), (6, 7), (4, 7)], 1)

/-- The claw `K_1,3` with center `0`, and bound `K = 1`. -/
private abbrev claw : IntervalGraphCompletionInstance :=
  (4, [(0, 1), (0, 2), (0, 3)], 1)

private theorem claw_adj (u v : Fin 4) :
    (Graph claw).Adj u v ↔ u ≠ v ∧ (u = 0 ∨ v = 0) := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The claw is not a line graph. In `L(H)` the center would be an edge `e` of `H`, and each of
the three leaves an edge sharing an endpoint with `e`; two of them share the same endpoint, so
they are adjacent in `L(H)`, while distinct leaves of the claw are not adjacent. -/
private theorem claw_not_isLineGraph :
    ¬ MetaMathlibExt.SimpleGraph.IsLineGraph (Graph claw) := by
  rintro ⟨k, H, ⟨e⟩⟩
  have meet : ∀ i : Fin 4, i ≠ 0 →
      ∃ v, v ∈ (e 0 : Sym2 (Fin k)) ∧ v ∈ (e i : Sym2 (Fin k)) := by
    intro i hi
    have h : (Graph claw).Adj 0 i := (claw_adj 0 i).2 ⟨hi.symm, Or.inl rfl⟩
    exact (SimpleGraph.lineGraph_adj_iff_exists.1 (e.map_adj_iff.2 h)).2
  have apart : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j → ∀ v,
      v ∈ (e i : Sym2 (Fin k)) → v ∈ (e j : Sym2 (Fin k)) → False := by
    intro i j hi hj hij v hvi hvj
    have hne : e i ≠ e j := fun h => hij (e.injective h)
    have hadj := e.map_adj_iff.1 (SimpleGraph.lineGraph_adj_iff_exists.2 ⟨hne, v, hvi, hvj⟩)
    exact ((claw_adj i j).1 hadj).2.elim hi hj
  obtain ⟨a, ha, ha1⟩ := meet 1 (by decide)
  obtain ⟨b, hb, hb2⟩ := meet 2 (by decide)
  obtain ⟨c, hc, hc3⟩ := meet 3 (by decide)
  by_cases hab : a = b
  · subst hab; exact apart 1 2 (by decide) (by decide) (by decide) a ha1 hb2
  have hz : (e 0 : Sym2 (Fin k)) = s(a, b) := (Sym2.mem_and_mem_iff hab).1 ⟨ha, hb⟩
  rw [hz, Sym2.mem_iff] at hc
  rcases hc with rfl | rfl
  · exact apart 1 3 (by decide) (by decide) (by decide) c ha1 hc3
  · exact apart 2 3 (by decide) (by decide) (by decide) c hb2 hc3

/-- Each 4-cycle needs a chord to become an interval graph, and the two chords are different
edges, so one extra edge is not enough. -/
private theorem twoC4_infeasible : ¬ IntervalGraphCompletionFeasible twoC4 := by
  rintro ⟨H, hle, hcard, hI⟩
  have lo : ∀ u v, (Graph twoC4).Adj u v → H.Adj u v := fun u v h => hle h
  have mem : ∀ u v : Fin 8, H.Adj u v → ¬ (Graph twoC4).Adj u v →
      s(u, v) ∈ H.edgeSet \ (Graph twoC4).edgeSet :=
    fun u v h h' =>
      ⟨(SimpleGraph.mem_edgeSet _).2 h, fun hh => h' ((SimpleGraph.mem_edgeSet _).1 hh)⟩
  have c1 : H.Adj 0 2 ∨ H.Adj 1 3 := by
    by_contra h
    simp only [not_or] at h
    exact no_induced_c4 hI (lo 0 1 (by decide)) (lo 1 2 (by decide)) (lo 2 3 (by decide))
      (lo 3 0 (by decide)) (by decide) (by decide) h.1 h.2
  have c2 : H.Adj 4 6 ∨ H.Adj 5 7 := by
    by_contra h
    simp only [not_or] at h
    exact no_induced_c4 hI (lo 4 5 (by decide)) (lo 5 6 (by decide)) (lo 6 7 (by decide))
      (lo 7 4 (by decide)) (by decide) (by decide) h.1 h.2
  have two : ∀ e f : Sym2 (Fin 8), e ∈ H.edgeSet \ (Graph twoC4).edgeSet →
      f ∈ H.edgeSet \ (Graph twoC4).edgeSet → e ≠ f → False := by
    intro e f he hf hne
    have := Set.ncard_le_ncard (Set.insert_subset_iff.2 ⟨he, Set.singleton_subset_iff.2 hf⟩)
      (Set.toFinite _)
    rw [Set.ncard_pair hne] at this
    have : twoC4.2.2 = 1 := rfl
    omega
  rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2 <;>
    exact two _ _ (mem _ _ h1 (by decide)) (mem _ _ h2 (by decide)) (by decide)

/-- `p3` is the line graph of `p4`: vertex `i` is the edge `i - (i + 1)` of `p4`. -/
private theorem p3_isLineGraph : MetaMathlibExt.SimpleGraph.IsLineGraph (Graph p3) :=
  isLineGraph_of _ (Graph p4) (fun i => [s(0, 1), s(1, 2), s(2, 3)].getD i s(0, 0)) (by decide)
    (by decide) (by decide) (by decide)

/-- A 4-cycle is its own line graph, and so are two disjoint 4-cycles: vertex `i` is the edge
from `i` to the next vertex of its cycle. -/
private theorem twoC4_isLineGraph : MetaMathlibExt.SimpleGraph.IsLineGraph (Graph twoC4) :=
  isLineGraph_of _ (Graph twoC4)
    (fun i => [s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(4, 5), s(5, 6), s(6, 7), s(7, 4)].getD i
      s(0, 0)) (by decide) (by decide) (by decide) (by decide)

/-- The decision problem accepts the path with `K = 1`: a line graph and already an interval
graph. -/
example : intervalGraphCompletionLineGraphsDec (bitEncode p3) = true := by
  have hw : WellFormed p3 := ⟨by unfold IntervalGraphCompletion.WellFormed; decide, p3_isLineGraph⟩
  have hf : IntervalGraphCompletionFeasible p3 :=
    ⟨Graph p3, le_rfl, by simp,
      interval_of _ (fun v => v) (fun v => v + 1) (fun v => by omega) (by decide)⟩
  simp [intervalGraphCompletionLineGraphsDec, bitDecode_bitEncode, hw, hf]

/-- Two disjoint 4-cycles with `K = 1` are a well-formed line graph instance that needs two extra
edges: rejected. -/
example : intervalGraphCompletionLineGraphsDec (bitEncode twoC4) = false := by
  have hw : WellFormed twoC4 :=
    ⟨by unfold IntervalGraphCompletion.WellFormed; decide, twoC4_isLineGraph⟩
  simp [intervalGraphCompletionLineGraphsDec, bitDecode_bitEncode, hw, twoC4_infeasible]

/-- The claw is an interval graph (center `[0, 2]`, leaves `[0, 0]`, `[1, 1]`, `[2, 2]`), so it
needs no extra edge, but it is not a line graph: rejected. -/
example : IntervalGraphCompletionFeasible claw ∧
    intervalGraphCompletionLineGraphsDec (bitEncode claw) = false := by
  have hw : ¬ WellFormed claw := fun h => claw_not_isLineGraph h.2
  refine ⟨⟨Graph claw, le_rfl, by simp, interval_of _ (fun v => [0, 0, 1, 2].getD v 0)
    (fun v => [2, 0, 1, 2].getD v 0) (by decide) (by decide)⟩, ?_⟩
  simp [intervalGraphCompletionLineGraphsDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : intervalGraphCompletionLineGraphsDec [true] = false := by
  have h : bitDecode (α := IntervalGraphCompletionInstance) [true] = none := rfl
  simp [intervalGraphCompletionLineGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphs
