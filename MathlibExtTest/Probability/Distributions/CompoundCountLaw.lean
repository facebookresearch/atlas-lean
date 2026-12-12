/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Distributions.CompoundCountLaw

open MeasureTheory ProbabilityTheory

-- At a deterministic initial mark the three independent summands have zero variance.
example (f : ℕ →+ ℝ) (n : ℕ) : HasCountMoments (countSumLaw (Measure.dirac n) 3) f
    (3 * f n) 0 := by
  have h : HasCountMoments (Measure.dirac n) f (f n) 0 :=
    ⟨memLp_dirac (by simp), by simp, by simp⟩
  simpa using h.countSum f 3
