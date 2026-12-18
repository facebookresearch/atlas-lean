/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ComputationalBiology.ShortCycleMomentEstimator
import Mathlib.Tactic.NormNum

/-! # Regression check with no observed 2-cycles -/

open WantedExt.Biology.ShortCycleMomentEstimatorWanted

example {γ : ℝ} (hγ : 0 < γ) : 0 < (1 / (1 - Real.exp (-γ))) * γ / 3 := by
  have h := (short_cycle_moment_estimator 1 0 0 (by norm_num) γ hγ).2.2.2.1
  simpa only [Nat.cast_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero, zero_add] using h
