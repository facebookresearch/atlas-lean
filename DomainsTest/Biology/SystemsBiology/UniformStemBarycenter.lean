/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.UniformStemBarycenter

open MeasureTheory RootSystemMeasure

-- Shifting the horizontal position changes the root, but not its depth law.
example (a b : ℝ) : (uniformStem a).1.map Prod.fst = (uniformStem b).1.map Prod.fst := by
  simp [uniformStem]

example (a b : ℝ) (h : a ≠ b) : (uniformStem a).1 ≠ (uniformStem b).1 := by
  intro heq
  have eq := congrArg (fun μ : ProbabilityMeasure (ℝ × ℝ) ↦ μ.map Prod.snd) heq
  have hv : Measure.dirac a = Measure.dirac b := by
    simpa [uniformStem] using congrArg (fun p : ProbabilityMeasure ℝ ↦ (p : Measure ℝ)) eq
  have bad := congrArg (fun μ : Measure ℝ ↦ μ ({a} : Set ℝ)) hv
  simp [h.symm] at bad
