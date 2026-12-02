/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.SquaresMeasureComparison

/-!
# Comparing the squares with a continuous measure: API checks

The transforms at `s = 1`, `μ̂(1) = ζ(2)` and `μ̂'(1) = 2`, and the distribution functions at
`t = 4`.
-/

@[expose] public section

open Complex MeasureTheory Set MetaMathlibExt

/-- At `s = 1`, `μ̂(1) = ζ(2)`. -/
example : ∫ t in Ioi 0, (t : ℂ) ^ (-(1 : ℂ))
    ∂((Measure.sum fun n : ℕ => Measure.dirac ((n : ℝ) + 1)).map fun u : ℝ => u ^ 2) =
      riemannZeta 2 := by
  rw [(squares_measure_comparison.2.2.2.2 1 (by norm_num)).1, mul_one]

/-- At `s = 1`, `μ̂'(1) = 2`. -/
example : ∫ t in Ioi 0, (t : ℂ) ^ (-(1 : ℂ))
    ∂((Measure.dirac (1 : ℝ) + volume.restrict (Ici (1 : ℝ))).map fun u : ℝ => u ^ 2) = 2 := by
  rw [(squares_measure_comparison.2.2.2.2 1 (by norm_num)).2]
  norm_num

/-- The distribution functions compare at `t = 4`. -/
example : (Measure.sum fun n : ℕ => Measure.dirac ((n : ℝ) + 1)).map (fun u : ℝ => u ^ 2)
    (Ioc 0 4) ≤
      (Measure.dirac (1 : ℝ) + volume.restrict (Ici (1 : ℝ))).map (fun u : ℝ => u ^ 2) (Ioc 0 4) :=
  squares_measure_comparison.2.1 4 (by norm_num)

#check @squares_measure_comparison
