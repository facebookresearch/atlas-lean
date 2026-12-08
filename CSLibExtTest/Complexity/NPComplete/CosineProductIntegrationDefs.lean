/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CosineProductIntegrationDefs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace MetaMathlibExt.Complexity.NPComplete.CosineProductIntegration

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : CosineProductIntegrationInstance) :
    cosineProductIntegrationNonzeroDec (bitEncode i) = true ↔
      WellFormed i ∧ CosineProductIntegrationNonzeroFeasible i := by
  simp [cosineProductIntegrationNonzeroDec, bitDecode_bitEncode]

/-- An integer is a pair `(positive part, negative part)`. -/
example : intOf (1, 0) = 1 ∧ intOf (0, 1) = -1 ∧ intOf (3, 3) = 0 := by decide

/-- The empty product is `1`, whose integral over `[0, 2π]` is `2π`. -/
private theorem empty_feasible : CosineProductIntegrationNonzeroFeasible [] := by
  simp [CosineProductIntegrationNonzeroFeasible, Real.pi_ne_zero]

/-- The decision problem accepts the empty product. -/
example : cosineProductIntegrationNonzeroDec (bitEncode ([] : CosineProductIntegrationInstance)) =
    true := by
  have hw : WellFormed ([] : CosineProductIntegrationInstance) := by simp [WellFormed]
  simp [cosineProductIntegrationNonzeroDec, bitDecode_bitEncode, hw, empty_feasible]

/-- The product `cos θ · cos (-θ) = cos² θ` integrates to `π`: the signs `1, -1` balance. -/
private theorem balanced_feasible :
    CosineProductIntegrationNonzeroFeasible
      ([(1, 0), (0, 1)] : CosineProductIntegrationInstance) := by
  simp only [CosineProductIntegrationNonzeroFeasible, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, intOf]
  push_cast
  simp only [one_mul, neg_one_mul, Real.cos_neg, mul_one, ← sq, integral_cos_sq]
  simp [Real.pi_ne_zero]

/-- The decision problem accepts the balanced pair `1, -1`. -/
example : cosineProductIntegrationNonzeroDec
    (bitEncode ([(1, 0), (0, 1)] : CosineProductIntegrationInstance)) = true := by
  have hw : WellFormed ([(1, 0), (0, 1)] : CosineProductIntegrationInstance) := by
    unfold WellFormed; decide
  simp [cosineProductIntegrationNonzeroDec, bitDecode_bitEncode, hw, balanced_feasible]

/-- A single `cos θ` integrates to `0` over a full period. -/
private theorem single_infeasible :
    ¬ CosineProductIntegrationNonzeroFeasible ([(1, 0)] : CosineProductIntegrationInstance) := by
  simp [CosineProductIntegrationNonzeroFeasible, intOf, integral_cos]

/-- The decision problem rejects the well-formed single cosine. -/
example : WellFormed ([(1, 0)] : CosineProductIntegrationInstance) ∧
    cosineProductIntegrationNonzeroDec
      (bitEncode ([(1, 0)] : CosineProductIntegrationInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [cosineProductIntegrationNonzeroDec, bitDecode_bitEncode, single_infeasible]

/-- The pair `(1, 1)` encodes `0`, so `cos 0 = 1` and feasibility alone holds. -/
private theorem zero_feasible :
    CosineProductIntegrationNonzeroFeasible ([(1, 1)] : CosineProductIntegrationInstance) := by
  simp [CosineProductIntegrationNonzeroFeasible, intOf, Real.pi_ne_zero]

/-- Well-formedness requires canonical pairs, so the decision problem rejects `(1, 1)`. -/
example : ¬ WellFormed ([(1, 1)] : CosineProductIntegrationInstance) ∧
    cosineProductIntegrationNonzeroDec
      (bitEncode ([(1, 1)] : CosineProductIntegrationInstance)) = false := by
  have hw : ¬ WellFormed ([(1, 1)] : CosineProductIntegrationInstance) := by
    unfold WellFormed; decide
  exact ⟨hw, by simp [cosineProductIntegrationNonzeroDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : cosineProductIntegrationNonzeroDec [true] = false := by
  have h : bitDecode (α := CosineProductIntegrationInstance) [true] = none := rfl
  simp [cosineProductIntegrationNonzeroDec, h]

end MetaMathlibExt.Complexity.NPComplete.CosineProductIntegration
