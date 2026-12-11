/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UniformMeanTiltExponent

open InformationTheory Real MeasureTheory ProbabilityTheory Set

-- With two samples the bound applies directly to their sum.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hu : ∀ i, pdf.IsUniform (X i) (Icc (0:ℝ) 1) P) :
    let g := 1/(exp 1-1)
    P.real {ω | 2*g ≤ X 0 ω + X 1 ω} ≤ exp (-2*(g-log (exp 1-1))) := by
  simpa [Finset.sum_range_succ] using (uniform_mean_tilt_exponent X hm hi hu).2.2.2 2 (by decide)
