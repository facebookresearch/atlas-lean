/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SkewOptimalSilenceValue
import Mathlib.Tactic

open InformationTheory Set

-- At three fifths the exact ceiling is 3/25, attained by a physical strict optimizer.
example : let f:=fun a e x : ℝ => x*(1-x)*(a+e*x)/(1+a+e*x)
    ∃ a≥0,∃ e>0,f a e (3/5)=3/25 ∧ ∀ x∈Icc (0:ℝ) 1,x≠3/5 → f a e x<3/25 := by
  intro f; exact (skew_optimal_silence_value (3/5) (3/25) (by constructor <;> norm_num)).mpr
    (by constructor <;> norm_num)
