/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.WeightedDiameterZeroOneDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.WeightedDiameterZeroOne

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.WeightedDiameter (WeightedDiameterInstance)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : WeightedDiameterInstance) :
    weightedDiameterZeroOneDec (bitEncode i) = true ↔ WellFormed i ∧ WeightedDiameter.WeightedDiameterFeasible i := by
  simp [weightedDiameterZeroOneDec, bitDecode_bitEncode]

/-- On one vertex the one-vertex path joins every pair of vertices, with length `0`. -/
private theorem nilPath (u v : Fin 1) :
    ∃ p : (WeightedDiameter.Graph ((1, [], [], 2) : WeightedDiameter.WeightedDiameterInstance)).Walk u v,
      p.IsPath ∧ WeightedDiameter.weightedLength ((1, [], [], 2) :
        WeightedDiameter.WeightedDiameterInstance) [] p ≤ 2 := by
  obtain rfl := Subsingleton.elim u v
  exact ⟨.nil, .nil, by simp [WeightedDiameter.weightedLength]⟩

/-- One vertex has diameter `0`, within `K = 2`. -/
example :
    weightedDiameterZeroOneDec (bitEncode ((1, [], [], 2) : WeightedDiameterInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold WeightedDiameter.WellFormed; decide, by simp, rfl⟩, [],
    List.Perm.refl _, nilPath⟩

/-- Two vertices without an edge are not joined by any walk. -/
private theorem no_walk
    (p : (WeightedDiameter.Graph ((2, [], [], 2) : WeightedDiameter.WeightedDiameterInstance)).Walk 0 1) : False := by
  have hbot : WeightedDiameter.Graph ((2, [], [], 2) : WeightedDiameter.WeightedDiameterInstance) = ⊥ := by
    ext u v
    simp [WeightedDiameter.Graph, Cslib.Complexity.Karp.edgeGraph]
  have := p.reachable
  rw [hbot, SimpleGraph.reachable_bot] at this
  exact absurd this (by decide)

/-- Two vertices without an edge are at infinite distance. -/
example :
    WellFormed ((2, [], [], 2) : WeightedDiameterInstance) ∧
      weightedDiameterZeroOneDec (bitEncode ((2, [], [], 2) : WeightedDiameterInstance)) =
        false := by
  have hf : ¬ WeightedDiameter.WeightedDiameterFeasible
      ((2, [], [], 2) : WeightedDiameterInstance) := by
    rintro ⟨ℓ, -, h⟩
    obtain ⟨p, -⟩ := h 0 1
    exact no_walk p
  exact ⟨⟨by unfold WeightedDiameter.WellFormed; decide, by simp, rfl⟩,
    by simp [weightedDiameterZeroOneDec, bitDecode_bitEncode, hf]⟩

/-- A length `2`, and a bound other than `2`, are malformed. -/
example : ¬ WellFormed ((2, [(0, 1)], [2], 2) : WeightedDiameterInstance) ∧
    ¬ WellFormed ((1, [], [], 1) : WeightedDiameterInstance) :=
  ⟨fun h => absurd (h.2.1 2 (List.mem_singleton_self _)) (by decide),
    fun h => absurd h.2.2 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : weightedDiameterZeroOneDec [true] = false := by
  have h : bitDecode (α := WeightedDiameterInstance) [true] = none := rfl
  simp [weightedDiameterZeroOneDec, h]

end MetaMathlibExt.Complexity.NPComplete.WeightedDiameterZeroOne
