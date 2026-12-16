/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.IntervalSlopeEnergy

open Set MeasureTheory Real Filter
open scoped ENNReal

-- A cell of length three must weight the square of its average slope by three.
example (f : ℝ → ℝ) (hf : AbsolutelyContinuousOnInterval f 1 4)
    (hi : IntegrableOn (fun x ↦ |deriv f x| ^ (2 : ℝ)) (Ioc 1 4)) :
    3 * (|f 4 - f 1| / 3) ^ (2 : ℝ) ≤ ∫ x in Ioc 1 4, |deriv f x| ^ (2 : ℝ) := by
  have hu : (⋃ _ : Unit, Ioc (1 : ℝ) 4) = Ioc 1 4 := iUnion_const _
  have h := summable_disjoint_interval_slope_energy (ι := Unit) (a := fun _ ↦ 1) (b := fun _ ↦ 4)
    (show (1 : ℝ) ≤ 2 by norm_num) (fun _ ↦ by norm_num)
    (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim) (fun _ ↦ hf) (by rwa [hu])
  simpa [hu, tsum_fintype, show (4 : ℝ) - 1 = 3 by norm_num] using h.2

-- At p = 1 the absolute increments are summable, with no assumption that f itself is integrable.
example (f : ℝ → ℝ) (hf : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval f a b)
    (hg : Integrable (deriv f)) : Summable (fun n : ℤ ↦ |f ((n : ℝ) + 1) - f n|) := by
  simpa only [rpow_one] using (summable_integer_increments_of_memLp_deriv (p := 1) le_rfl hf
    (by simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable] using hg)).1

-- For a square-integrable derivative the sum of squared integer increments has constant one.
example (f : ℝ → ℝ) (hf : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval f a b)
    (hg : MemLp (deriv f) 2) :
    (∑' n : ℤ, (f ((n : ℝ) + 1) - f n) ^ 2) ≤ ∫ x, (deriv f x) ^ 2 := by
  have hh := summable_integer_increments_of_memLp_deriv (p := 2) (by norm_num) hf
    (by simpa using hg)
  simpa only [rpow_two, sq_abs] using hh.2
