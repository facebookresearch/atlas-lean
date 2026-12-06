/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.WeightedDiameterDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.WeightedDiameter

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : WeightedDiameterInstance) :
    weightedDiameterDec (bitEncode i) = true ↔ WellFormed i ∧ WeightedDiameterFeasible i := by
  simp [weightedDiameterDec, bitDecode_bitEncode]

/-- On one vertex the one-vertex path joins every pair of vertices, with length `0`. -/
private theorem nilPath (u v : Fin 1) :
    ∃ p : (WeightedDiameter.Graph ((1, [], [], 1) : WeightedDiameter.WeightedDiameterInstance)).Walk u v,
      p.IsPath ∧ WeightedDiameter.weightedLength ((1, [], [], 1) :
        WeightedDiameter.WeightedDiameterInstance) [] p ≤ 1 := by
  obtain rfl := Subsingleton.elim u v
  exact ⟨.nil, .nil, by simp [WeightedDiameter.weightedLength]⟩

/-- `edgeLength` pairs the `k`-th listed edge with the `k`-th length, in either orientation, and
is `0` for a pair that is not listed. -/
example :
    WeightedDiameter.edgeLength ((3, [(0, 1), (1, 2)], [4, 7], 9) : WeightedDiameterInstance)
        [4, 7] 2 1 = 7 ∧
      WeightedDiameter.edgeLength ((3, [(0, 1), (1, 2)], [4, 7], 9) : WeightedDiameterInstance)
        [4, 7] 0 2 = 0 := by
  decide

/-- One vertex has diameter `0`. -/
example : weightedDiameterDec (bitEncode ((1, [], [], 1) : WeightedDiameterInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, [], List.Perm.refl _, nilPath⟩

/-- Two vertices without an edge are not joined by any walk. -/
private theorem no_walk
    (p : (WeightedDiameter.Graph ((2, [], [], 1) : WeightedDiameter.WeightedDiameterInstance)).Walk 0 1) : False := by
  have hbot : WeightedDiameter.Graph ((2, [], [], 1) : WeightedDiameter.WeightedDiameterInstance) = ⊥ := by
    ext u v
    simp [WeightedDiameter.Graph, Cslib.Complexity.Karp.edgeGraph]
  have := p.reachable
  rw [hbot, SimpleGraph.reachable_bot] at this
  exact absurd this (by decide)

/-- Two vertices without an edge are at infinite distance. -/
example :
    WellFormed ((2, [], [], 1) : WeightedDiameterInstance) ∧
      weightedDiameterDec (bitEncode ((2, [], [], 1) : WeightedDiameterInstance)) = false := by
  have hf : ¬ WeightedDiameterFeasible ((2, [], [], 1) : WeightedDiameterInstance) := by
    rintro ⟨ℓ, -, h⟩
    obtain ⟨p, -⟩ := h 0 1
    exact no_walk p
  exact ⟨by unfold WellFormed; decide, by simp [weightedDiameterDec, bitDecode_bitEncode, hf]⟩

/-- Fewer lengths than edges, and the bound `0`, are malformed. -/
example : ¬ WellFormed ((2, [(0, 1)], [], 1) : WeightedDiameterInstance) ∧
    ¬ WellFormed ((1, [], [], 0) : WeightedDiameterInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : weightedDiameterDec [true] = false := by
  have h : bitDecode (α := WeightedDiameterInstance) [true] = none := rfl
  simp [weightedDiameterDec, h]

end MetaMathlibExt.Complexity.NPComplete.WeightedDiameter
