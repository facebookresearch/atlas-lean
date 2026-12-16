/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RobotFlowShopEqualProcessingDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopEqualProcessing

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : RobotFlowShopEqualProcessingInstance) :
    robotFlowShopEqualProcessingDec (bitEncode i) = true ↔
      WellFormed i ∧ RobotFlowShopEqualProcessingFeasible i := by
  simp [robotFlowShopEqualProcessingDec, bitDecode_bitEncode]

/-- Job `j` becomes the three tasks `[p, tⱼ, p]` on `M₁`, the robot and `M₂`, with the shared
processing time `p`. -/
example : toFlowShop ((2, [0, 5], 9) : RobotFlowShopEqualProcessingInstance) =
    (3, [[2, 0, 2], [2, 5, 2]], 9) := rfl

/-- One job runs its three unit tasks at `0`, `1` and `2` and ends by `3`: accepted. -/
example : robotFlowShopEqualProcessingDec
    (bitEncode ((1, [1], 3) : RobotFlowShopEqualProcessingInstance)) = true := by
  have hf : RobotFlowShopEqualProcessingFeasible (1, [1], 3) :=
      ⟨fun p _ => p.1, by decide, by decide, by decide⟩
  simp [robotFlowShopEqualProcessingDec, bitDecode_bitEncode, WellFormed, hf]

/-- The robot task starts at `1` at the earliest and the last task at `2`, so the bound `2` fails:
rejected. -/
example : robotFlowShopEqualProcessingDec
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

/-- The robot carries one job at a time: two jobs offset by one unit end by `4`. -/
example : RobotFlowShopEqualProcessingFeasible (1, [1, 1], 4) :=
    ⟨fun p j => p.1 + j.1, by decide, by decide, by decide⟩

/-- Both robot tasks start at `1` or later and may not overlap, so one job reaches `M₂` at `3`
or later and ends after the bound `3`. -/
example : ¬ RobotFlowShopEqualProcessingFeasible (1, [1, 1], 3) := by
  rintro ⟨σ, hend, hdis, hord⟩
  have e0 := hend ⟨2, by decide⟩ ⟨0, by decide⟩
  have e1 := hend ⟨2, by decide⟩ ⟨1, by decide⟩
  have a0 := hord ⟨0, by decide⟩ (by decide) ⟨0, by decide⟩
  have a1 := hord ⟨0, by decide⟩ (by decide) ⟨1, by decide⟩
  have b0 := hord ⟨1, by decide⟩ (by decide) ⟨0, by decide⟩
  have b1 := hord ⟨1, by decide⟩ (by decide) ⟨1, by decide⟩
  have d := hdis ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  change σ ⟨2, _⟩ ⟨0, _⟩ + 1 ≤ 3 at e0
  change σ ⟨2, _⟩ ⟨1, _⟩ + 1 ≤ 3 at e1
  change σ ⟨0, _⟩ ⟨0, _⟩ + 1 ≤ σ ⟨1, _⟩ ⟨0, _⟩ at a0
  change σ ⟨0, _⟩ ⟨1, _⟩ + 1 ≤ σ ⟨1, _⟩ ⟨1, _⟩ at a1
  change σ ⟨1, _⟩ ⟨0, _⟩ + 1 ≤ σ ⟨2, _⟩ ⟨0, _⟩ at b0
  change σ ⟨1, _⟩ ⟨1, _⟩ + 1 ≤ σ ⟨2, _⟩ ⟨1, _⟩ at b1
  change σ ⟨1, _⟩ ⟨0, _⟩ + 1 ≤ σ ⟨1, _⟩ ⟨1, _⟩ ∨ σ ⟨1, _⟩ ⟨1, _⟩ + 1 ≤ σ ⟨1, _⟩ ⟨0, _⟩ at d
  omega

/-- Every instance is well formed. -/
example (i : RobotFlowShopEqualProcessingInstance) : WellFormed i := trivial

/-- A lone continuation bit is a truncated instance encoding. -/
example : robotFlowShopEqualProcessingDec [true] = false := by
  have h : bitDecode (α := RobotFlowShopEqualProcessingInstance) [true] = none := rfl
  simp [robotFlowShopEqualProcessingDec, h]

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopEqualProcessing
