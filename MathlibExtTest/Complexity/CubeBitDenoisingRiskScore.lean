/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeBitDenoisingRiskScore
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (i : Fin n) (g : BoolCube n → ℝ) (r : ℝ) (hr : r ∈ Set.Ioc (0:ℝ) 1)
    (u v : BoolCube n → ℝ)
    (hu : ∀ x, boolNoiseOp r u x = boolNoiseOp r (fun y => (g y-cubeVal (x i))^2) x)
    (hv : ∀ x, boolNoiseOp r v x = boolNoiseOp r (fun y => (g y-cubeVal (x i))^2) x) : u=v := by
  have h := (cube_bit_denoising_risk_score i g r hr).2.2
  exact ((h u).mp (funext hu)).trans ((h v).mp (funext hv)).symm
