/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MostProbableExplanationDefs
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.MostProbableExplanation

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Cslib.MachineLearning.GraphicalModels

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : MostProbableExplanationInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : MostProbableExplanationInstance) :
    mostProbableExplanationDec (bitEncode i) = true ↔
      WellFormed i ∧ MostProbableExplanationFeasible i := by
  simp [mostProbableExplanationDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : MostProbableExplanationInstance)
    (h : ¬ WellFormed i) : mostProbableExplanationDec (bitEncode i) = false := by
  simp [mostProbableExplanationDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : mostProbableExplanationDec [true] = false := by
  have h : bitDecode (α := MostProbableExplanationInstance) [true] = none := rfl
  simp [mostProbableExplanationDec, h]

/-- A table row is a distribution: `d` fractions with positive denominators summing to `1`. -/
example : IsDistribution 2 [(1, 2), (1, 2)] := by norm_num [IsDistribution]

example : ¬ IsDistribution 2 [(1, 2), (1, 3)] := by norm_num [IsDistribution]

/-- The threshold `((p⁺, p⁻), q)` is `(p⁺ - p⁻) / q`. -/
example : threshold (1, [], [], ((3, 1), 4)) = 1 / 2 := by norm_num [threshold]

/-- The network with no nodes. -/
private def b₀ : BayesNet (Fin 1) 0 := ⟨fun k => k.elim0, fun k => k.elim0⟩

/-- With no nodes and no evidence, the empty instantiation has probability `1 > 0`. -/
example : mostProbableExplanationDec (enc (1, [], [], ((0, 0), 1))) = true := by
  refine (accepts_encoding _).2 ⟨by unfold WellFormed IsNode IsDistribution; decide, ⟨0⟩, b₀,
    fun k => k.elim0, fun k => k.elim0, ?_⟩
  have h1 : b₀.joint (fun k => k.elim0) = 1 := Chain.joint_zero _ _
  simp [threshold, h1]

/-- A zero denominator `q` in the threshold is malformed, so the instance is rejected. -/
example : mostProbableExplanationDec (enc (1, [], [], ((0, 0), 0))) = false :=
  rejects_malformed _ (by unfold WellFormed IsNode IsDistribution; decide)

end MetaMathlibExt.Complexity.NPComplete.MostProbableExplanation
