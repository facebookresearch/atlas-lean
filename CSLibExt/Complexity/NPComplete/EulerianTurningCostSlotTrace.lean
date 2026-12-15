/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingTrace
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostVariablePorts

/-!
# The pairing induced on a variable's original slots

The uniform state on the ring yields the alternating pairing of its original positions. Thus
one strand of the ring joins the two clause slots of an occurrence exactly when that literal is
false in the uniform state. This formulation is derived here from the port enumeration and the
local paths of the ring.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

/-- The terminal at a position in the variable's original cyclic order. -/
def variableTerminal {r : ℕ} (p : Fin (4 * r + 2)) : Fin (2 * r + 1) × Bool :=
  junctionRingPort (2 * r + 1) (p.cast (by omega))

/-- Distinct positions in the original order give distinct terminals. -/
theorem variableTerminal_injective (r : ℕ) : Function.Injective (@variableTerminal r) := by
  intro p q h
  have hp := (junctionRingPort_bijective (variableRingHalfDegree_odd r)).1 h
  exact Fin.ext (congrArg (fun k : Fin (2 * (2 * r + 1)) => k.val) hp)

/-- Every ring terminal appears at an original slot. -/
theorem variableTerminal_surjective (r : ℕ) : Function.Surjective (@variableTerminal r) := by
  intro t
  obtain ⟨i, hi⟩ := (junctionRingPort_bijective (variableRingHalfDegree_odd r)).2 t
  refine ⟨i.cast (by omega), ?_⟩
  exact hi

private theorem junctionRingNext_cast {n m : ℕ} (h : n = m) (p : Fin n) :
    (junctionRingNext p).cast h = junctionRingNext (p.cast h) := by
  subst m
  rfl

private theorem junctionRingPrev_cast {n m : ℕ} (h : n = m) (p : Fin n) :
    (junctionRingPrev p).cast h = junctionRingPrev (p.cast h) := by
  subst m
  rfl

/-- The ring mate corresponds to the mate in the alternating pairing of the original slots. -/
theorem variableTerminal_mate {r : ℕ} (state : Bool) (p : Fin (4 * r + 2)) :
    variableTerminal (variableMate state p) =
      junctionTerminalMate state (variableTerminal p) := by
  have hs : (((p.val % 2 == 0) == !state) = true) ↔
      (variableTerminal p).2 = !state := beq_iff_eq
  unfold variableMate junctionTerminalMate
  by_cases h : (variableTerminal p).2 = !state
  · rw [ite_eq_left (hs.mpr h), ite_eq_left h]
    unfold variableTerminal
    rw [junctionRingNext_cast, junctionRingPort_next]
  · rw [ite_eq_right (fun h' => h (hs.mp h')), ite_eq_right h]
    unfold variableTerminal
    rw [junctionRingPrev_cast, junctionRingPort_prev]

/-- Two original slots belong to the same join precisely if they coincide or are paired by the
alternating matching. -/
theorem variableTerminal_segment_eq_iff {r : ℕ} (state : Bool) (p q : Fin (4 * r + 2)) :
    junctionSegment state (.inr (variableTerminal q)) =
      junctionSegment state (.inr (variableTerminal p)) ↔ q = p ∨ q = variableMate state p := by
  rw [junctionSegment_terminal_eq_iff, ← variableTerminal_mate]
  constructor
  · rintro (h | h)
    · exact Or.inl (variableTerminal_injective r h)
    · exact Or.inr (variableTerminal_injective r h)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- When a literal is false, the only terminals on the join of either of its clause slots are
that pair of slots. -/
theorem variableTerminal_occurrence_segment_eq_iff {r : ℕ} (i : Fin r) {state sign : Bool}
    (hfalse : state ≠ sign) (p : Fin (4 * r + 2)) :
    junctionSegment state (.inr (variableTerminal p)) =
      junctionSegment state (.inr (variableTerminal (occurrencePort i sign 0))) ↔
      p = occurrencePort i sign 0 ∨ p = occurrencePort i sign 1 := by
  rw [variableTerminal_segment_eq_iff, (variableMate_occurrence_pair_iff i state sign).mpr hfalse]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
