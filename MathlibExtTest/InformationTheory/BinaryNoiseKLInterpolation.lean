/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryNoiseKLInterpolation
import Mathlib.Tactic.Linarith

open Set
open MathlibExt.InformationTheory (bernoulliKL)

example :
    let F := fun x : ℝ =>
      bernoulliKL ((1+Real.sqrt x*(2*(3/4:ℝ)-1))/2)
        ((1+Real.sqrt x*(2*(1/4:ℝ)-1))/2)
    F (1/2) ≤ (F (1/4) + F (3/4))/2 := by
  let F := fun x : ℝ =>
    bernoulliKL ((1+Real.sqrt x*(2*(3/4:ℝ)-1))/2)
      ((1+Real.sqrt x*(2*(1/4:ℝ)-1))/2)
  change F (1/2) ≤ (F (1/4) + F (3/4))/2
  have hc : ConvexOn ℝ (Icc (0:ℝ) 1) F :=
    InformationTheory.binary_noise_kl_interpolation
      (p := 3/4) (q := 1/4) (by constructor <;> norm_num)
      (by constructor <;> norm_num)
  have h := hc.2 (show (1/4:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (show (3/4:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2:ℝ) + 1/2 = 1 by norm_num)
  change F ((1/2)*(1/4)+(1/2)*(3/4)) ≤ (1/2)*F (1/4)+(1/2)*F (3/4) at h
  rw [show (1/2:ℝ)*(1/4)+(1/2)*(3/4) = 1/2 by norm_num] at h
  linarith only [h]
