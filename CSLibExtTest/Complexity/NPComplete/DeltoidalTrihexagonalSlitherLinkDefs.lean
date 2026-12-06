/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DeltoidalTrihexagonalSlitherLinkDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.DeltoidalTrihexagonalSlitherLink

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : DeltoidalTrihexagonalSlitherLinkInstance) :
    deltoidalTrihexagonalSlitherLinkDec (bitEncode i) = true ↔ WellFormed i ∧ DeltoidalTrihexagonalSlitherLinkFeasible i := by
  simp [deltoidalTrihexagonalSlitherLinkDec, bitDecode_bitEncode]

/-- A side of kite `0` of hexagon `(0, 0)` is an edge of the grid of any instance with a
hexagon. -/
private theorem kite0_adj (i : DeltoidalTrihexagonalSlitherLinkInstance) (hw : 0 < width i)
    (hh : 0 < height i) {p q : ℕ × ℕ} (hpq : p ≠ q) (h : s(p, q) ∈ kiteSides 0 0 0) :
    (Graph i).Adj p q :=
  (SimpleGraph.fromRel_adj _ _ _).2 ⟨hpq, Or.inl ⟨0, hw, 0, hh, 0, by decide, h⟩⟩

/-- The boundary of kite `0` of hexagon `(0, 0)`: `Z, M₅, P₀, M₀, Z`. -/
private def kiteLoop (i : DeltoidalTrihexagonalSlitherLinkInstance) (hw : 0 < width i)
    (hh : 0 < height i) : (Graph i).Walk (2, 1) (2, 1) :=
  .cons (v := (0, 1)) (kite0_adj i hw hh (by decide) (by simp [kiteSides, kites]))
    (.cons (v := (0, 0)) (kite0_adj i hw hh (by decide) (by simp [kiteSides, kites]))
      (.cons (v := (1, 0)) (kite0_adj i hw hh (by decide) (by simp [kiteSides, kites]))
        (.cons (kite0_adj i hw hh (by decide) (by simp [kiteSides, kites])) .nil)))

/-- The boundary of a kite is a cycle. -/
private theorem kiteLoop_isCycle (i : DeltoidalTrihexagonalSlitherLinkInstance)
    (hw : 0 < width i) (hh : 0 < height i) : (kiteLoop i hw hh).IsCycle := by
  simp [kiteLoop, SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.cons_isPath_iff]

/-- The kite boundary uses all four sides of kite `0`. -/
private theorem kiteLoop_count (i : DeltoidalTrihexagonalSlitherLinkInstance) (hw : 0 < width i)
    (hh : 0 < height i) : (kiteSides 0 0 0).countP (· ∈ (kiteLoop i hw hh).edges) = 4 := by
  simp [kiteSides, kites, kiteLoop]

/-- The kite boundary solves a one-hexagon grid whose kite `0` has the clue `4`, and no other
clue among kites `0, …, 5`. -/
private theorem kiteLoop_solves (i : DeltoidalTrihexagonalSlitherLinkInstance) (hw : width i = 1)
    (hh : height i = 1) (h0 : clue i 0 0 0 = 5) (hk : ∀ k, 0 < k → k < 6 → clue i 0 0 k = 0) :
    DeltoidalTrihexagonalSlitherLinkFeasible i := by
  refine ⟨_, kiteLoop i (by omega) (by omega), kiteLoop_isCycle _ _ _,
    fun r hr c hc k hk' hpos => ?_⟩
  obtain rfl : r = 0 := by omega
  obtain rfl : c = 0 := by omega
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [kiteLoop_count, h0]
  · rw [hk k hk0 hk'] at hpos
    exact absurd hpos (lt_irrefl 0)

/-- One hexagon whose kite `0` has the clue `4`. -/
private abbrev four : DeltoidalTrihexagonalSlitherLinkInstance := [[[5, 0, 0, 0, 0, 0]]]

/-- One hexagon whose kite `0` has the clue `5`. -/
private abbrev five : DeltoidalTrihexagonalSlitherLinkInstance := [[[6, 0, 0, 0, 0, 0]]]

/-- The decision problem accepts `four`, solved by the boundary of kite `0`. -/
example : deltoidalTrihexagonalSlitherLinkDec (bitEncode four) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, kiteLoop_solves _ rfl rfl rfl fun k h1 h2 => by
    interval_cases k <;> rfl⟩

/-- It rejects `five`: a kite has four sides, so no cycle meets the clue `5`. -/
example : WellFormed five ∧ deltoidalTrihexagonalSlitherLinkDec (bitEncode five) = false := by
  have hinf : ¬ DeltoidalTrihexagonalSlitherLinkFeasible five := by
    rintro ⟨u, cyc, -, h⟩
    have h1 := h 0 (by decide) 0 (by decide) 0 (by decide) (by decide)
    have h2 := List.countP_le_length (p := fun e => decide (e ∈ cyc.edges)) (l := kiteSides 0 0 0)
    rw [show (kiteSides 0 0 0).length = 4 from rfl] at h2
    change _ + 1 = 6 at h1
    omega
  exact ⟨by unfold WellFormed; decide, by
    simp [deltoidalTrihexagonalSlitherLinkDec, bitDecode_bitEncode, hinf]⟩

/-- It rejects a hexagon with five clue entries: missing entries read as no clue, so the kite
boundary still solves it, and only the six-entries check rejects it. -/
example : DeltoidalTrihexagonalSlitherLinkFeasible [[[5, 0, 0, 0, 0]]] ∧
    deltoidalTrihexagonalSlitherLinkDec
      (bitEncode ([[[5, 0, 0, 0, 0]]] : DeltoidalTrihexagonalSlitherLinkInstance)) = false := by
  have hw : ¬ WellFormed ([[[5, 0, 0, 0, 0]]] : DeltoidalTrihexagonalSlitherLinkInstance) := by
    unfold WellFormed; decide
  exact ⟨kiteLoop_solves _ rfl rfl rfl fun k h1 h2 => by interval_cases k <;> rfl, by
    simp [deltoidalTrihexagonalSlitherLinkDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : deltoidalTrihexagonalSlitherLinkDec [true] = false := by
  have h : bitDecode (α := DeltoidalTrihexagonalSlitherLinkInstance) [true] = none := rfl
  simp [deltoidalTrihexagonalSlitherLinkDec, h]

end MetaMathlibExt.Complexity.NPComplete.DeltoidalTrihexagonalSlitherLink
