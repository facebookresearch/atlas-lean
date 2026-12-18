/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RobotFlowShopConstantTransport.Membership

/-!
# Tests for `F2;R1|t_j=T|C_max` membership in NP

Two instances with the bound `0` are accepted, one with no job and a positive transport time and
one whose tasks all have length `0`, and one with a positive transport time is rejected. A malformed
bit string is rejected. NP membership supplies a polynomial-time verifier that accepts
the one-job instance with bound `3` and rejects every bounded certificate for the same job with
bound `2`.
-/

namespace CSLibExtTest.Complexity.NPComplete.RobotFlowShopConstantTransport.Membership

open MetaMathlibExt.Complexity.NPComplete.RobotFlowShopConstantTransport
open MetaMathlibExt.BitstringEncoding

private theorem yesAccepted : robotFlowShopConstantTransportDec
    (bitEncode (([(1, 1)], 1, 3) : RobotFlowShopConstantTransportInstance)) = true := by
  have hf : RobotFlowShopConstantTransportFeasible ([(1, 1)], 1, 3) :=
    ⟨fun p _ => p.1, by decide, by decide, by decide⟩
  simp [robotFlowShopConstantTransportDec, bitDecode_bitEncode, WellFormed, hf]

private theorem noRejected : robotFlowShopConstantTransportDec
    (bitEncode (([(1, 1)], 1, 2) : RobotFlowShopConstantTransportInstance)) = false := by
  have hf : ¬ RobotFlowShopConstantTransportFeasible ([(1, 1)], 1, 2) := by
    rintro ⟨σ, hend, -, hord⟩
    have e := hend ⟨2, by decide⟩ ⟨0, by decide⟩
    have o0 := hord ⟨0, by decide⟩ (by decide) ⟨0, by decide⟩
    have o1 := hord ⟨1, by decide⟩ (by decide) ⟨0, by decide⟩
    change σ ⟨2, _⟩ ⟨0, _⟩ + 1 ≤ 2 at e
    change σ ⟨0, _⟩ ⟨0, _⟩ + 1 ≤ σ ⟨1, _⟩ ⟨0, _⟩ at o0
    change σ ⟨1, _⟩ ⟨0, _⟩ + 1 ≤ σ ⟨2, _⟩ ⟨0, _⟩ at o1
    omega
  simp [robotFlowShopConstantTransportDec, bitDecode_bitEncode, hf]

-- With no job, the bound `0` is met even though the transport time is `4`.
example : robotFlowShopConstantTransportDec
    (bitEncode (([], 4, 0) : RobotFlowShopConstantTransportInstance)) = true := by
  have hf : RobotFlowShopConstantTransportFeasible ([], 4, 0) :=
    ⟨fun _ _ => 0, by decide, by decide, by decide⟩
  simp [robotFlowShopConstantTransportDec, bitDecode_bitEncode, WellFormed, hf]

-- Two jobs whose tasks all have length `0` meet the bound `0`.
example : robotFlowShopConstantTransportDec
    (bitEncode (([(0, 0), (0, 0)], 0, 0) : RobotFlowShopConstantTransportInstance)) = true := by
  have hf : RobotFlowShopConstantTransportFeasible ([(0, 0), (0, 0)], 0, 0) :=
    ⟨fun _ _ => 0, by decide, by decide, by decide⟩
  simp [robotFlowShopConstantTransportDec, bitDecode_bitEncode, WellFormed, hf]

-- A job with zero processing times but transport time `1` does not meet the bound `0`.
example : robotFlowShopConstantTransportDec
    (bitEncode (([(0, 0)], 1, 0) : RobotFlowShopConstantTransportInstance)) = false := by
  have hf : ¬ RobotFlowShopConstantTransportFeasible ([(0, 0)], 1, 0) := by
    rintro ⟨σ, hend, -, -⟩
    have e := hend ⟨1, by decide⟩ ⟨0, by decide⟩
    change σ ⟨1, _⟩ ⟨0, _⟩ + 1 ≤ 0 at e
    omega
  simp [robotFlowShopConstantTransportDec, bitDecode_bitEncode, hf]

-- A bit string with an unterminated first frame is not an instance.
example : robotFlowShopConstantTransportDec [true] = false := rfl

-- The verifier from NP membership accepts the one-job instance with bound `3` and rejects every
-- bounded certificate for the bound `2`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      (∃ w : List Bool, w.length ≤
          p.eval (bitEncode (([(1, 1)], 1, 3) : RobotFlowShopConstantTransportInstance)).length ∧
        R (bitEncode (([(1, 1)], 1, 3) : RobotFlowShopConstantTransportInstance), w) = true) ∧
      ∀ w : List Bool, w.length ≤
          p.eval (bitEncode (([(1, 1)], 1, 2) : RobotFlowShopConstantTransportInstance)).length →
        R (bitEncode (([(1, 1)], 1, 2) : RobotFlowShopConstantTransportInstance), w) = false := by
  obtain ⟨p, R, hR, hL⟩ := robotFlowShopConstantTransport_mem_NP
  obtain ⟨w, hw, hv⟩ := (hL _).mp yesAccepted
  refine ⟨p, R, hR, ⟨w, hw, hv⟩, ?_⟩
  intro u hu
  rw [Bool.eq_false_iff]
  intro hv
  have hy := (hL _).mpr ⟨u, hu, hv⟩
  simp only [noRejected, Bool.false_eq_true] at hy

end CSLibExtTest.Complexity.NPComplete.RobotFlowShopConstantTransport.Membership
