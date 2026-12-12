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
example (f : ℕ →+ ℝ) (n : ℕ) : HasCountMoments ((Measure.dirac n).convPow 3) f
    (3 * f n) 0 := by
  have h : HasCountMoments (Measure.dirac n) f (f n) 0 :=
    ⟨memLp_dirac (by simp), by simp, by simp⟩
  simpa using h.convPow f (measurable_of_countable _) 3

-- The same theorem applies to a nondiscrete space; countability is not required.
example (μ : Measure ℝ) [IsProbabilityMeasure μ] {a v : ℝ}
    (h : HasCountMoments μ id a v) (n : ℕ) : HasCountMoments (μ.convPow n) id (n * a) (n * v) :=
  h.convPow (AddMonoidHom.id ℝ) measurable_id n
