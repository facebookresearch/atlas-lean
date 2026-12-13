/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RobotFlowShopEqualProcessing.Membership

/-!
# Tests for `F2;R1|p_ij=p;t_j|C_max` membership in NP

Two instances with the bound `0` are accepted, one with no job and one whose tasks all have
length `0`, and a malformed bit string is rejected. NP membership supplies a polynomial-time
verifier that accepts the one-job instance with bound `3` and rejects every bounded certificate
for the same job with bound `2`.
-/

namespace CSLibExtTest.Complexity.NPComplete.RobotFlowShopEqualProcessing.Membership

open MetaMathlibExt.Complexity.NPComplete.RobotFlowShopEqualProcessing
open MetaMathlibExt.BitstringEncoding

private theorem yesAccepted : robotFlowShopEqualProcessingDec
    (bitEncode ((1, [1], 3) : RobotFlowShopEqualProcessingInstance)) = true := by
  have hf : RobotFlowShopEqualProcessingFeasible (1, [1], 3) :=
    ⟨fun p _ => p.1, by decide, by decide, by decide⟩
  simp [robotFlowShopEqualProcessingDec, bitDecode_bitEncode, WellFormed, hf]

private theorem noRejected : robotFlowShopEqualProcessingDec
    (bitEncode ((1, [1], 2) : RobotFlowShopEqualProcessingInstance)) = false := by
  have hf : ¬ RobotFlowShopEqualProcessingFeasible (1, [1], 2) := by
    rintro ⟨σ, hend, -, hord⟩
    have e := hend ⟨2, by decide⟩ ⟨0, by decide⟩
    have o0 := hord ⟨0, by decide⟩ (by decide) ⟨0, by decide⟩
    have o1 := hord ⟨1, by decide⟩ (by decide) ⟨0, by decide⟩
    change σ ⟨2, _⟩ ⟨0, _⟩ + 1 ≤ 2 at e
    change σ ⟨0, _⟩ ⟨0, _⟩ + 1 ≤ σ ⟨1, _⟩ ⟨0, _⟩ at o0
    change σ ⟨1, _⟩ ⟨0, _⟩ + 1 ≤ σ ⟨2, _⟩ ⟨0, _⟩ at o1
    omega
  simp [robotFlowShopEqualProcessingDec, bitDecode_bitEncode, hf]

-- With no job, the bound `0` is met.
example : robotFlowShopEqualProcessingDec
    (bitEncode ((5, [], 0) : RobotFlowShopEqualProcessingInstance)) = true := by
  have hf : RobotFlowShopEqualProcessingFeasible (5, [], 0) :=
    ⟨fun _ _ => 0, by decide, by decide, by decide⟩
  simp [robotFlowShopEqualProcessingDec, bitDecode_bitEncode, WellFormed, hf]

-- Two jobs whose tasks all have length `0` meet the bound `0`.
example : robotFlowShopEqualProcessingDec
    (bitEncode ((0, [0, 0], 0) : RobotFlowShopEqualProcessingInstance)) = true := by
  have hf : RobotFlowShopEqualProcessingFeasible (0, [0, 0], 0) :=
    ⟨fun _ _ => 0, by decide, by decide, by decide⟩
  simp [robotFlowShopEqualProcessingDec, bitDecode_bitEncode, WellFormed, hf]

-- A bit string with an unterminated first frame is not an instance.
example : robotFlowShopEqualProcessingDec [true] = false := rfl

-- The verifier from NP membership accepts the one-job instance with bound `3` and rejects every
-- bounded certificate for the bound `2`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      (∃ w : List Bool, w.length ≤
          p.eval (bitEncode ((1, [1], 3) : RobotFlowShopEqualProcessingInstance)).length ∧
        R (bitEncode ((1, [1], 3) : RobotFlowShopEqualProcessingInstance), w) = true) ∧
      ∀ w : List Bool, w.length ≤
          p.eval (bitEncode ((1, [1], 2) : RobotFlowShopEqualProcessingInstance)).length →
        R (bitEncode ((1, [1], 2) : RobotFlowShopEqualProcessingInstance), w) = false := by
  obtain ⟨p, R, hR, hL⟩ := robotFlowShopEqualProcessing_mem_NP
  obtain ⟨w, hw, hv⟩ := (hL _).mp yesAccepted
  refine ⟨p, R, hR, ⟨w, hw, hv⟩, ?_⟩
  intro u hu
  rw [Bool.eq_false_iff]
  intro hv
  have hy := (hL _).mpr ⟨u, hu, hv⟩
  simp only [noRejected, Bool.false_eq_true] at hy

end CSLibExtTest.Complexity.NPComplete.RobotFlowShopEqualProcessing.Membership
