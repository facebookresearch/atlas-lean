/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConvergentDenominatorSeries
import Mathlib.Analysis.Real.Sqrt

-- Test the integer part as well as convergence; the series gives √2 − 1, not √2.
example : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n /
    ((GenContFract.of (Real.sqrt 2)).dens n * (GenContFract.of (Real.sqrt 2)).dens (n + 1)))
    (Real.sqrt 2 - 1) := by
  have h := GenContFract.hasSum_alternating_convergent_denominators irrational_sqrt_two
  have hf : ⌊Real.sqrt 2⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  simpa [hf] using h
