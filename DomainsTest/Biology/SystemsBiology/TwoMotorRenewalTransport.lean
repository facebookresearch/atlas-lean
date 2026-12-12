/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.TwoMotorRenewalTransport
import Mathlib.Tactic.NormNum

open ProbabilityTheory TwoMotorRenewalTransport
open scoped NNReal

private noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable def quarter : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
private noncomputable def threeQuarters : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩

-- Equal first-detachment rates, competing reattachment/detachment rates (1,3) and (3,1),
-- and stiffness ratio 1:2 give branch jump variances 1/8 and 1/2, respectively.
example : Var[id; reattachmentJumpLaw half quarter threeQuarters (1/8) (1/2)] = 13/64 ∧
    Var[id; reattachmentJumpLaw half quarter threeQuarters (1/8) (1/2)] ≠ 5/32 := by
  rw [(reattachmentJump_moments ..).2]
  norm_num [half, quarter, threeQuarters]

-- Censoring changes the two equally likely branches to weights one quarter and three quarters.
example : (1 / 2 * (1 : ℝ) + 1 / 2 * 3) / (1 / 2 + 1 / 2) = 2 ∧
    (1 / 2 * (1 / 4 : ℝ) * 1 + 1 / 2 * (3 / 4) * 3) /
      (1 / 2 * (1 / 4) + 1 / 2 * (3 / 4)) = 5 / 2 := by
  norm_num

-- With equal stiffnesses and identical branch return probabilities the discrepancy vanishes.
example (q : unitInterval) : Var[id; reattachmentJumpLaw half q q (1/4) (1/4)] = (q : ℝ) / 4 := by
  rw [(reattachmentJump_moments ..).2]
  norm_num [half]
  ring
