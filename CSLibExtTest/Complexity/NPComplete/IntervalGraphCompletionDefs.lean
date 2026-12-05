/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionDefs
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : IntervalGraphCompletionInstance) :
    intervalGraphCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ IntervalGraphCompletionFeasible i := by
  simp [intervalGraphCompletionDec, bitDecode_bitEncode]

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

/-- The path `0 - 1 - 2` with bound `K = 1`. -/
private abbrev p3 : IntervalGraphCompletionInstance :=
  (3, [(0, 1), (1, 2)], 1)

/-- The path `0 - 1 - 2` with bound `K = 0`. -/
private abbrev p3Zero : IntervalGraphCompletionInstance :=
  (3, [(0, 1), (1, 2)], 0)

/-- The 4-cycle `0 - 1 - 2 - 3 - 0` with bound `K = 1`. -/
private abbrev c4 : IntervalGraphCompletionInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (0, 3)], 1)

/-- The 4-cycle with the chord `0 - 2` added. -/
private abbrev c4Chord : IntervalGraphCompletionInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (0, 3), (0, 2)], 1)

/-- Two disjoint 4-cycles `0, 1, 2, 3` and `4, 5, 6, 7` with bound `K = 1`. -/
private abbrev twoC4 : IntervalGraphCompletionInstance :=
  (8, [(0, 1), (1, 2), (2, 3), (0, 3), (4, 5), (5, 6), (6, 7), (4, 7)], 1)

/-- The intervals `[0, 1]`, `[1, 2]`, `[2, 3]` represent the path. -/
private theorem p3_interval : IsIntervalGraph (Graph p3) :=
  interval_of _ (fun v => v) (fun v => v + 1) (fun v => by omega) (by decide)

/-- An interval graph needs no extra edge. -/
private theorem p3_feasible : IntervalGraphCompletionFeasible p3 :=
  ⟨Graph p3, le_rfl, by simp, p3_interval⟩

/-- The decision problem accepts the path with `K = 1`. -/
example : intervalGraphCompletionDec (bitEncode p3) = true := by
  have hw : WellFormed p3 := by unfold WellFormed; decide
  simp [intervalGraphCompletionDec, bitDecode_bitEncode, hw, p3_feasible]

/-- The chord `0 - 2` turns the 4-cycle into an interval graph (intervals `[0, 4]`, `[3, 3]`,
`[2, 6]`, `[4, 4]`), so one extra edge suffices and the decision problem accepts. -/
example : intervalGraphCompletionDec (bitEncode c4) = true := by
  have hw : WellFormed c4 := by unfold WellFormed; decide
  have hI : IsIntervalGraph (Graph c4Chord) :=
    interval_of _ (fun v => [0, 3, 2, 4].getD v 0) (fun v => [4, 3, 6, 4].getD v 0) (by decide)
      (by decide)
  have hle : Graph c4 ≤ Graph c4Chord := fun u v h => by revert u v; decide
  have hsub : (Graph c4Chord).edgeSet \ (Graph c4).edgeSet ⊆ {s(0, 2)} := by
    rintro e ⟨he, he'⟩
    induction e using Sym2.ind with
    | h u v =>
      rw [SimpleGraph.mem_edgeSet] at he he'
      rw [Set.mem_singleton_iff]
      revert u v
      decide
  have hf : IntervalGraphCompletionFeasible c4 :=
    ⟨Graph c4Chord, hle,
      (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (Set.ncard_singleton _).le, hI⟩
  simp [intervalGraphCompletionDec, bitDecode_bitEncode, hw, hf]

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

/-- Two disjoint 4-cycles with `K = 1` are well formed but need two extra edges: rejected. -/
example : intervalGraphCompletionDec (bitEncode twoC4) = false := by
  have hw : WellFormed twoC4 := by unfold WellFormed; decide
  simp [intervalGraphCompletionDec, bitDecode_bitEncode, hw, twoC4_infeasible]

/-- `K = 0` is malformed, although the path needs no extra edge. -/
example : IntervalGraphCompletionFeasible p3Zero ∧
    intervalGraphCompletionDec (bitEncode p3Zero) = false := by
  have hw : ¬ WellFormed p3Zero := fun h => absurd h.2 (by decide)
  exact ⟨⟨Graph p3Zero, le_rfl, by simp, p3_interval⟩,
    by simp [intervalGraphCompletionDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : intervalGraphCompletionDec [true] = false := by
  have h : bitDecode (α := IntervalGraphCompletionInstance) [true] = none := rfl
  simp [intervalGraphCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletion
