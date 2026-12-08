/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphMotionPlanningDefs

namespace MetaMathlibExt.Complexity.NPComplete.GraphMotionPlanning

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : GraphMotionPlanningInstance) :
    graphMotionPlanningDec (bitEncode i) = true ↔ WellFormed i ∧ GraphMotionPlanningFeasible i := by
  simp [graphMotionPlanningDec, bitDecode_bitEncode]

/-- The robot starts at `0` on the single edge `0 - 1` and must reach `1` in one step. -/
private abbrev yes : GraphMotionPlanningInstance := (2, [(0, 1)], 0, 1, [], 1)

/-- The same, with an obstacle on the goal `1`. -/
private abbrev no : GraphMotionPlanningInstance := (2, [(0, 1)], 0, 1, [1], 1)

/-- The graph with the single edge `0 - 1` is connected. -/
private theorem edge_connected (s t : ℕ) (W : List ℕ) (K : ℕ) :
    (Graph ((2, [(0, 1)], s, t, W, K) : GraphMotionPlanningInstance)).Connected := by
  have h : (Graph ((2, [(0, 1)], s, t, W, K) : GraphMotionPlanningInstance)).Adj 0 1 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine SimpleGraph.Connected.mk (fun u v => ?_)
  fin_cases u <;> fin_cases v
  · rfl
  · exact h.reachable
  · exact h.symm.reachable
  · rfl

/-- The instance `yes` is well formed. -/
private theorem yes_wellFormed : WellFormed yes :=
  ⟨by decide, edge_connected _ _ _ _, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

/-- The instance `no` is well formed: an obstacle may sit on the goal. -/
example : WellFormed no :=
  ⟨by decide, edge_connected _ _ _ _, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

/-- The instance `yes` is feasible: the robot moves from `0` to `1`. -/
private theorem yes_feasible : GraphMotionPlanningFeasible yes := by
  refine ⟨1, le_rfl, fun k => if k = 0 then 0 else 1, fun _ => ∅, rfl, by decide, rfl, ?_⟩
  intro k hk
  obtain rfl : k = 0 := by omega
  exact Or.inl ⟨by simp [Graph, Cslib.Complexity.Karp.edgeGraph], by simp, rfl⟩

/-- The instance `no` is infeasible: in one step the robot can stay at `0` or move onto `1`, which
the obstacle occupies. -/
private theorem no_not_feasible : ¬ GraphMotionPlanningFeasible no := by
  rintro ⟨τ, hτ, R, O, hR0, hO0, hRτ, hstep⟩
  have hR0' : R 0 = 0 := Fin.ext hR0
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hτ with rfl | rfl
  · simp [hR0'] at hRτ
  · have hR1 : R 1 = 1 := Fin.ext hRτ
    have hO : (1 : Fin 2) ∈ O 0 := by rw [hO0]; decide
    rcases hstep 0 (by omega) with ⟨-, h, -⟩ | ⟨h, -⟩
    · rw [hR1] at h
      exact h hO
    · rw [hR1, hR0'] at h
      exact absurd h (by decide)

/-- With no step at all, a start equal to the goal is already solved. -/
example : GraphMotionPlanningFeasible ((2, [(0, 1)], 0, 0, [], 1) : GraphMotionPlanningInstance) :=
  ⟨0, by decide, fun _ => 0, fun _ => ∅, rfl, by decide, rfl, fun _ h => absurd h (by omega)⟩

/-- An obstacle may move onto a free neighbour, while the robot stays. -/
example : Step (Graph ((3, [(0, 1), (1, 2)], 0, 2, [1], 2) : GraphMotionPlanningInstance)) 0 {1}
    0 {2} := by
  refine Or.inr ⟨rfl, 1, by simp, 2, by simp [Graph, Cslib.Complexity.Karp.edgeGraph], by simp,
    by decide, by decide⟩

/-- The decision problem accepts the encoding of `yes`. -/
example : graphMotionPlanningDec (bitEncode yes) = true := by
  simp [graphMotionPlanningDec, bitDecode_bitEncode, yes_wellFormed, yes_feasible]

/-- It rejects the encoding of `no`, a well-formed instance whose goal is blocked. -/
example : graphMotionPlanningDec (bitEncode no) = false := by
  simp [graphMotionPlanningDec, bitDecode_bitEncode, no_not_feasible]

/-- It rejects a malformed feasible instance: with the bound `K = 0` and start equal to goal the
empty scheme works, and only the requirement `0 < K` rejects it. -/
example :
    GraphMotionPlanningFeasible ((2, [(0, 1)], 0, 0, [], 0) : GraphMotionPlanningInstance) ∧
      graphMotionPlanningDec
        (bitEncode ((2, [(0, 1)], 0, 0, [], 0) : GraphMotionPlanningInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1)], 0, 0, [], 0) : GraphMotionPlanningInstance) :=
    fun h => absurd h.2.2.2.2.2.2.2 (by decide)
  refine ⟨⟨0, le_rfl, fun _ => 0, fun _ => ∅, rfl, by decide, rfl, fun _ h => absurd h (by omega)⟩,
    by simp [graphMotionPlanningDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the start `2` is not a vertex. -/
example : ¬ WellFormed ((2, [(0, 1)], 2, 1, [], 1) : GraphMotionPlanningInstance) :=
  fun h => absurd h.2.2.1 (by decide)

/-- Malformed: an obstacle on the start. -/
example : ¬ WellFormed ((2, [(0, 1)], 0, 1, [0], 1) : GraphMotionPlanningInstance) :=
  fun h => absurd h.2.2.2.2.2.2.1 (by decide)

/-- Malformed: the graph is disconnected, as vertex `2` has no neighbour. -/
example : ¬ WellFormed ((3, [(0, 1)], 0, 1, [], 1) : GraphMotionPlanningInstance) := by
  rintro ⟨-, hc, -⟩
  obtain ⟨p⟩ := hc.preconnected 2 0
  cases p with
  | cons h _ =>
    revert h
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- A lone continuation bit is a truncated instance encoding. -/
example : graphMotionPlanningDec [true] = false := by
  have h : bitDecode (α := GraphMotionPlanningInstance) [true] = none := rfl
  simp [graphMotionPlanningDec, h]

end MetaMathlibExt.Complexity.NPComplete.GraphMotionPlanning
