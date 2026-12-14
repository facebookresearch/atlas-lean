/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FrequencyAllocationDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.FrequencyAllocation

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : FrequencyAllocationInstance) :
    frequencyAllocationDec (bitEncode i) = true ↔ WellFormed i ∧ FrequencyAllocationFeasible i := by
  simp [frequencyAllocationDec, bitDecode_bitEncode]

/-- Two adjacent nodes with frequencies `{1, 2}` and `{2, 3}`, bounds `M` and target `K`. -/
private abbrev pair (M : List ℕ) (K : ℕ) : FrequencyAllocationInstance := (2, [(0, 1)], [[1, 2],
    [2, 3]], M, K)

/-- Giving node `0` the frequency `1` and node `1` the frequencies `2, 3` uses three frequencies:
the decision problem accepts `K = 3`. -/
example : frequencyAllocationDec (bitEncode (pair [2, 2] 3)) = true := by
  have hw : WellFormed (pair [2, 2] 3) := by unfold WellFormed ListColoring.WellFormed; decide
  have hf : FrequencyAllocationFeasible (pair [2, 2] 3) :=
    ⟨[[1], [2, 3]], rfl, by decide, fun e he => by
      simp only [List.mem_singleton] at he
      subst he
      intro a h1 h2
      simp at h1 h2
      omega, by decide⟩
  simp [frequencyAllocationDec, bitDecode_bitEncode, hw, hf]

/-- With at most one frequency per node, two nodes reach at most `2 < 3`: the decision problem
rejects. -/
example : WellFormed (pair [1, 1] 3) ∧ frequencyAllocationDec (bitEncode (pair [1,
    1] 3)) = false := by
  have hf : ¬ FrequencyAllocationFeasible (pair [1, 1] 3) := by
    rintro ⟨S, hlen, hS, -, hK⟩
    have h0 := (hS 0 (by decide)).2.2.2
    have h1 := (hS 1 (by decide)).2.2.2
    match S, hlen with
    | [a, b], _ =>
      simp at h0 h1 hK
      omega
  exact ⟨by unfold WellFormed ListColoring.WellFormed; decide,
    by simp [frequencyAllocationDec, bitDecode_bitEncode, hf]⟩

/-- Every node needs at least one frequency, so the bound `M_0 = 0` is infeasible. -/
example : ¬ FrequencyAllocationFeasible ((1, [], [[1]], [0], 1) : FrequencyAllocationInstance) := by
  rintro ⟨S, -, hS, -, -⟩
  obtain ⟨-, -, h1, h2⟩ := hS 0 (by decide)
  change _ ≤ 0 at h2
  omega

/-- A repeated frequency in a list is malformed, though one copy serves the node. -/
example : FrequencyAllocationFeasible ((1, [], [[1, 1]], [1], 1) : FrequencyAllocationInstance) ∧
    ¬ WellFormed ((1, [], [[1, 1]], [1], 1) : FrequencyAllocationInstance) :=
  ⟨⟨[[1]], rfl, by decide, fun e he => absurd he (by simp), by decide⟩,
    by unfold WellFormed ListColoring.WellFormed; decide⟩

/-- The frequency `0` is malformed, though it serves the node. -/
example : FrequencyAllocationFeasible ((1, [], [[0]], [1], 1) : FrequencyAllocationInstance) ∧
    ¬ WellFormed ((1, [], [[0]], [1], 1) : FrequencyAllocationInstance) :=
  ⟨⟨[[0]], rfl, by decide, fun e he => absurd he (by simp), by decide⟩,
    by unfold WellFormed ListColoring.WellFormed; decide⟩

/-- One bound per node is required: an extra bound is malformed. -/
example : FrequencyAllocationFeasible ((1, [], [[1]], [1, 1], 1) : FrequencyAllocationInstance) ∧
    ¬ WellFormed ((1, [], [[1]], [1, 1], 1) : FrequencyAllocationInstance) :=
  ⟨⟨[[1]], rfl, by decide, fun e he => absurd he (by simp), by decide⟩,
    by unfold WellFormed ListColoring.WellFormed; decide⟩

/-- The target `K = 0` is malformed, though any allocation meets it. -/
example : FrequencyAllocationFeasible ((1, [], [[1]], [1], 0) : FrequencyAllocationInstance) ∧
    ¬ WellFormed ((1, [], [[1]], [1], 0) : FrequencyAllocationInstance) :=
  ⟨⟨[[1]], rfl, by decide, fun e he => absurd he (by simp), by decide⟩,
    by unfold WellFormed ListColoring.WellFormed; decide⟩

/-- One frequency list per node is required: an extra list is malformed for the underlying LIST
COLORING instance. -/
example : FrequencyAllocationFeasible ((1, [], [[1], [2]], [1], 1) : FrequencyAllocationInstance) ∧
    ¬ WellFormed ((1, [], [[1], [2]], [1], 1) : FrequencyAllocationInstance) :=
  ⟨⟨[[1]], rfl, by decide, fun e he => absurd he (by simp), by decide⟩,
    by unfold WellFormed ListColoring.WellFormed; decide⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : frequencyAllocationDec [true] = false := by
  have h : bitDecode (α := FrequencyAllocationInstance) [true] = none := rfl
  simp [frequencyAllocationDec, h]

end MetaMathlibExt.Complexity.NPComplete.FrequencyAllocation
