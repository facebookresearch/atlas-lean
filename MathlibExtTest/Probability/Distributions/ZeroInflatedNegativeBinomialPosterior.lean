/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.ZeroInflatedNegativeBinomialPosterior

/-!
# Tests for the dropout posterior of a zero-inflated negative binomial count
-/

namespace ProbabilityTheory

open MeasureTheory
open scoped unitInterval

/-- With no dropout the posterior of an observed zero is zero: every zero comes from the
negative-binomial component. -/
example {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) (hzero : (θ / (θ + μ)) ^ θ ≠ 0) :
    (zinbJointMeasure 0 θ μ).real {((true : Bool), 0)} /
        (zinbJointMeasure 0 θ μ).real {z : Bool × ℕ | z.2 = 0} = 0 := by
  rw [zinbJointMeasure_posterior_dropout_zero 0 hθ hμ]
  simp [hzero]

/-- With certain dropout the posterior of an observed zero is one. -/
example {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    (zinbJointMeasure 1 θ μ).real {((true : Bool), 0)} /
        (zinbJointMeasure 1 θ μ).real {z : Bool × ℕ | z.2 = 0} = 1 := by
  rw [zinbJointMeasure_posterior_dropout_zero 1 hθ hμ]
  norm_num

end ProbabilityTheory
