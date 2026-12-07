/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IntervalGraphSandwichDefs
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.IntervalGraphSandwich

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletion (IsIntervalGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : IntervalGraphSandwichInstance) :
    intervalGraphSandwichDec (bitEncode i) = true ↔ WellFormed i ∧
    IntervalGraphSandwichFeasible i := by
  simp [intervalGraphSandwichDec, bitDecode_bitEncode]

private theorem lower_adj (i : IntervalGraphSandwichInstance) (u v : Fin i.1) :
    (Lower i).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

private theorem upper_adj (i : IntervalGraphSandwichInstance) (u v : Fin i.1) :
    (Upper i).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.2) :=
  SimpleGraph.fromRel_adj _ _ _

private instance (i : IntervalGraphSandwichInstance) : DecidableRel (Lower i).Adj :=
  fun u v => decidable_of_iff _ (lower_adj i u v).symm

private instance (i : IntervalGraphSandwichInstance) : DecidableRel (Upper i).Adj :=
  fun u v => decidable_of_iff _ (upper_adj i u v).symm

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

/-- The path `0 - 1 - 2` as both the required and the allowed edges. -/
private abbrev p3 : IntervalGraphSandwichInstance := (3, [(0, 1), (1, 2)], [(0, 1), (1, 2)])

/-- The 4-cycle `0 - 1 - 2 - 3 - 0` as both the required and the allowed edges. -/
private abbrev c4 : IntervalGraphSandwichInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (0, 3)], [(0, 1), (1, 2), (2, 3), (0, 3)])

/-- The required edge `0 - 1` and the allowed edges `1 - 0` (the same edge, reversed) and
`1 - 2`. -/
private abbrev between : IntervalGraphSandwichInstance := (3, [(0, 1)], [(1, 0), (1, 2)])

/-- The intervals `[0, 1]`, `[1, 2]`, `[2, 3]` represent the path. -/
private theorem p3_interval : IsIntervalGraph (Lower p3) :=
  interval_of _ (fun v => v) (fun v => v + 1) (fun v => by omega) (by decide)

/-- The decision problem accepts the path as both bounds: `H` is the path itself. -/
example : intervalGraphSandwichDec (bitEncode p3) = true := by
  have hw : WellFormed p3 := by unfold WellFormed; decide
  have hf : IntervalGraphSandwichFeasible p3 := ⟨Lower p3, le_rfl, le_rfl, p3_interval⟩
  simp [intervalGraphSandwichDec, bitDecode_bitEncode, hw, hf]

/-- The allowed list may write a required edge reversed, and `H` may use only some allowed
edges: the path `0 - 1` plus the isolated vertex `2` lies between the bounds. -/
example : intervalGraphSandwichDec (bitEncode between) = true := by
  have hw : WellFormed between := by unfold WellFormed; decide
  have hle : Lower between ≤ Upper between := fun u v h => by revert u v; decide
  have hI : IsIntervalGraph (Lower between) :=
    interval_of _ (fun v => if v = 2 then 5 else 0) (fun v => if v = 2 then 5 else 1)
      (by decide) (by decide)
  have hf : IntervalGraphSandwichFeasible between := ⟨Lower between, le_rfl, hle, hI⟩
  simp [intervalGraphSandwichDec, bitDecode_bitEncode, hw, hf]

/-- With both bounds the 4-cycle, the only candidate `H` is the 4-cycle, an induced 4-cycle, so
the well-formed instance is rejected. -/
example : intervalGraphSandwichDec (bitEncode c4) = false := by
  have hw : WellFormed c4 := by unfold WellFormed; decide
  have hf : ¬ IntervalGraphSandwichFeasible c4 := by
    rintro ⟨H, hlo, hup, hI⟩
    have lo : ∀ u v, (Lower c4).Adj u v → H.Adj u v := fun u v h => hlo h
    have up : ∀ u v, H.Adj u v → (Upper c4).Adj u v := fun u v h => hup h
    exact no_induced_c4 hI (lo 0 1 (by decide)) (lo 1 2 (by decide)) (lo 2 3 (by decide))
      (lo 3 0 (by decide)) (by decide) (by decide) (fun h => absurd (up _ _ h) (by decide))
      (fun h => absurd (up _ _ h) (by decide))
  simp [intervalGraphSandwichDec, bitDecode_bitEncode, hw, hf]

/-- The required edge `0 - 1` listed twice, allowed once. -/
private abbrev dup : IntervalGraphSandwichInstance := (2, [(0, 1), (0, 1)], [(0, 1)])

/-- A repeated required edge is malformed, although `H = 0 - 1` lies between the bounds. -/
example : IntervalGraphSandwichFeasible dup ∧ intervalGraphSandwichDec (bitEncode dup) = false := by
  have hw : ¬ WellFormed dup := by unfold WellFormed; decide
  refine ⟨⟨Upper dup, fun u v h => by revert u v; decide, le_rfl,
    interval_of _ (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (by decide)⟩, ?_⟩
  simp [intervalGraphSandwichDec, bitDecode_bitEncode, hw]

/-- A required edge missing from the allowed list is malformed. -/
example : ¬ WellFormed ((2, [(0, 1)], []) : IntervalGraphSandwichInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : intervalGraphSandwichDec [true] = false := by
  have h : bitDecode (α := IntervalGraphSandwichInstance) [true] = none := rfl
  simp [intervalGraphSandwichDec, h]

end MetaMathlibExt.Complexity.NPComplete.IntervalGraphSandwich
