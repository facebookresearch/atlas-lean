/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Integral.IntervalIntegral.MonotoneRatio

/-!
# Tests for monotone ratios of integrals
-/

@[expose] public section

open Set

namespace MathlibExtTest.MeasureTheory.Integral.IntervalIntegral.MonotoneRatio

-- `f (t) = 1` and `g (t) = t`: `f / g = 1 / t` is antitone, so
-- `(∫ t in 0..R, 1) / (∫ t in 0..R, t) = 2 / R` is antitone on `(0, 1]`.
example : AntitoneOn (fun R ↦ (∫ _ in (0 : ℝ)..R, (1 : ℝ)) / (∫ t in (0 : ℝ)..R, t)) (Ioc 0 1) :=
  antitoneOn_integral_div_integral continuousOn_const continuousOn_id (fun t ht ↦ ht.1)
    fun a ha c _ hac ↦ by
      simpa [one_div] using inv_anti₀ ha.1 hac

end MathlibExtTest.MeasureTheory.Integral.IntervalIntegral.MonotoneRatio
