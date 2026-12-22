/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import MathlibExt.Probability.Statistics.BAFRegression

/-!
# Least squares and the one-sided slope test for B-allele-frequency regression

The design has three covariates: an intercept, the signed frequency, and the
homozygote indicator. The null reference law below describes a test that
rejects for large positive values of the slope statistic. It assumes fixed
full-rank design and independent errors with a common positive variance.
-/

open scoped BigOperators NNReal

namespace MathlibExt.Probability.Statistics.BAFRegression

open MeasureTheory ProbabilityTheory

/-- The normal-equation estimate minimizes the squared error for a full-rank design. -/
theorem_wanted olsCoefficients_isLeastSquaresFit {ι : Type*} [Fintype ι]
    (g : ι → Homozygote) (pB y : ι → ℝ)
    (hGram : let X := regressionDesign g pB; (X.transpose * X).det ≠ 0) :
    let β := olsCoefficients (regressionDesign g pB) y
    IsLeastSquaresFit g pB y ⟨β 0, β 1, β 2⟩

/-- Under the null of zero slope, the statistic has the Student t law with `n - 3`
degrees of freedom. The reference law is the ratio of an independent standard
normal to the square root of a normalized sum of squares of standard normals. -/
theorem_wanted slopeTStatistic_gaussian_null {n : ℕ} (hn : 3 < n)
    (g : Fin n → Homozygote) (pB : Fin n → ℝ)
    (hGram : let X := regressionDesign g pB; (X.transpose * X).det ≠ 0)
    (β : Fin 3 → ℝ) (hNull : β 1 = 0) (variance : ℝ≥0) (hv : 0 < variance) :
    let X := regressionDesign g pB
    let d := n - 3
    Measure.map (fun ε : Fin n → ℝ => slopeTStatistic X (X.mulVec β + ε))
        (Measure.pi (fun _ : Fin n => gaussianReal 0 variance)) =
      Measure.map (fun z : Fin (d + 1) → ℝ =>
          z 0 / Real.sqrt ((∑ j : Fin d, (z j.succ) ^ 2) / (d : ℝ)))
        (Measure.pi (fun _ : Fin (d + 1) => gaussianReal 0 1))

end MathlibExt.Probability.Statistics.BAFRegression
