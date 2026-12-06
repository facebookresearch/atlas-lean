/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RobotFlowShopConstantTransportDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopConstantTransport

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : RobotFlowShopConstantTransportInstance) :
    robotFlowShopConstantTransportDec (bitEncode i) = true ↔
      WellFormed i ∧ RobotFlowShopConstantTransportFeasible i := by
  simp [robotFlowShopConstantTransportDec, bitDecode_bitEncode]

/-- Job `j` becomes the three tasks `[p₁ⱼ, T, p₂ⱼ]` on `M₁`, the robot and `M₂`, with the shared
transport time `T`. -/
example : toFlowShop (([(1, 2), (3, 4)], 5, 9) : RobotFlowShopConstantTransportInstance) =
    (3, [[1, 5, 2], [3, 5, 4]], 9) := rfl

/-- One job runs its three unit tasks at `0`, `1` and `2` and ends by `3`: accepted. -/
example : robotFlowShopConstantTransportDec
    (bitEncode (([(1, 1)], 1, 3) : RobotFlowShopConstantTransportInstance)) = true := by
  have hf : RobotFlowShopConstantTransportFeasible ([(1, 1)], 1, 3) :=
      ⟨fun p _ => p.1, by decide, by decide, by decide⟩
  simp [robotFlowShopConstantTransportDec, bitDecode_bitEncode, WellFormed, hf]

/-- The robot task starts at `1` at the earliest and the last task at `2`, so the bound `2` fails:
rejected. -/
example : robotFlowShopConstantTransportDec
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

/-- The robot carries one job at a time: two jobs offset by one unit end by `4`. -/
example : RobotFlowShopConstantTransportFeasible ([(1, 1), (1, 1)], 1, 4) :=
    ⟨fun p j => p.1 + j.1, by decide, by decide, by decide⟩

/-- Both robot tasks start at `1` or later and may not overlap, so one job reaches `M₂` at `3`
or later and ends after the bound `3`. -/
example : ¬ RobotFlowShopConstantTransportFeasible ([(1, 1), (1, 1)], 1, 3) := by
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
example (i : RobotFlowShopConstantTransportInstance) : WellFormed i := trivial

/-- A lone continuation bit is a truncated instance encoding. -/
example : robotFlowShopConstantTransportDec [true] = false := by
  have h : bitDecode (α := RobotFlowShopConstantTransportInstance) [true] = none := rfl
  simp [robotFlowShopConstantTransportDec, h]

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopConstantTransport
