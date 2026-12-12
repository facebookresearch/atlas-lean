/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeNoiseCommutant
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (L : (BoolCube n → ℝ) →ₗ[ℝ] (BoolCube n → ℝ))
    (h : ∀ f, L (boolNoiseOp (1/2) f)=boolNoiseOp (1/2) (L f)) (s : ℝ) (f : BoolCube n → ℝ) :
    L (boolNoiseOp s f)=boolNoiseOp s (L f) :=
  (cube_noise_commutant L (1/2) ⟨by norm_num,by norm_num⟩).2.mp h s f
