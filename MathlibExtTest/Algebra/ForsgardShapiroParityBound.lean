/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.ForsgardShapiroParityBound
import Mathlib.Tactic.NormNum

open Polynomial MathlibExt.Algebra.ForsgardShapiroParityBoundAMR21Problem0015Wanted

example : ¬ forsgardShapiroParityBound := forsgardShapiroParityBound_refuted

example : coeffDifference ((X + C (1 : ℝ)) ^ 2) 1 = 3 := by
  norm_num [coeffDifference, coeff_X_add_one_pow, Nat.choose]

example : (((X + C (1 : ℝ)) ^ 13) * (C 38 * X ^ 2 - C 89 * X + C 83)).eval (-1) = 0 := by
  norm_num

example : (((X + C (1 : ℝ)) ^ 13) * (C 38 * X ^ 2 - C 89 * X + C 83)).eval 0 = 83 := by
  norm_num
