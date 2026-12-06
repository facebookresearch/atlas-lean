/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrienteeringDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.Orienteering

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : OrienteeringInstance) :
    orienteeringDec (bitEncode i) = true ↔ WellFormed i ∧ OrienteeringFeasible i := by
  simp [orienteeringDec, bitDecode_bitEncode]

/-- Two vertices one unit apart, `s = 0`, `t = 1`, scores `0`, time limit `T` and target `0`. -/
private abbrev two (T : ℕ) : OrienteeringInstance := (2, [[0, 1], [1, 0]], 0, 1, [0, 0], T, 0)

/-- The edge from `0` to `1` in the complete graph on two vertices. -/
private theorem adj01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide

/-- The one-edge path from `0` to `1` takes time `1` and scores `0`. -/
private theorem two_feasible : OrienteeringFeasible (two 1) :=
  ⟨0, 1, adj01.toWalk, rfl, rfl, by simp, by simp [travelTime], by simp⟩

/-- Every walk from `0` to `1` starts with a step between distinct vertices, which takes time
`1`. -/
private theorem two_not_feasible : ¬ OrienteeringFeasible (two 0) := by
  rintro ⟨u, v, W, hu, hv, -, hT, -⟩
  have hne : u ≠ v := fun h => by
    have := congrArg Fin.val h
    rw [hu, hv] at this
    exact absurd this (by decide)
  cases W with
  | nil => exact hne rfl
  | @cons _ w _ h p =>
    have hstep : travelTime (two 0) u w = 1 := by
      have : u ≠ w := (⊤ : SimpleGraph (Fin 2)).ne_of_adj h
      revert this
      fin_cases u <;> fin_cases w <;> simp [travelTime]
    simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons] at hT
    change _ ≤ 0 at hT
    omega

/-- The decision problem accepts two vertices one unit apart with time limit `1`. -/
example : orienteeringDec (bitEncode (two 1)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed travelTime score; decide, two_feasible⟩

/-- It rejects the time limit `0`, a well-formed instance. -/
example : WellFormed (two 0) ∧ orienteeringDec (bitEncode (two 0)) = false :=
  ⟨by unfold WellFormed travelTime score; decide, by
    simp [orienteeringDec, bitDecode_bitEncode, two_not_feasible]⟩

/-- It rejects `s = t`: the empty path costs nothing, so the instance is feasible, and only the
requirement `s ≠ t` rejects it. -/
example : OrienteeringFeasible ((1, [[0]], 0, 0, [0], 0, 0) : OrienteeringInstance) ∧
    orienteeringDec (bitEncode ((1, [[0]], 0, 0, [0], 0, 0) : OrienteeringInstance)) =
      false := by
  have hw : ¬ WellFormed ((1, [[0]], 0, 0, [0], 0, 0) : OrienteeringInstance) := by
    unfold WellFormed travelTime score; decide
  exact ⟨⟨0, 0, .nil, rfl, rfl, by simp, by simp, by simp⟩, by
    simp [orienteeringDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : orienteeringDec [true] = false := by
  have h : bitDecode (α := OrienteeringInstance) [true] = none := rfl
  simp [orienteeringDec, h]

end MetaMathlibExt.Complexity.NPComplete.Orienteering
