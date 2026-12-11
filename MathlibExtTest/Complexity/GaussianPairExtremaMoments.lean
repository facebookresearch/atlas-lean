/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianPairExtremaMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory Real

example :
    let μ := gaussianReal 0 1
    let X := fun u v : ℝ => sqrt ((1+(0:ℝ))/2)*u+sqrt ((1-(0:ℝ))/2)*v
    let Y := fun u v : ℝ => sqrt ((1+(0:ℝ))/2)*u-sqrt ((1-(0:ℝ))/2)*v
    (∫ v : ℝ,(∫ u : ℝ,(max (X u v) (Y u v)-min (X u v) (Y u v))^2 ∂μ) ∂μ)=2 := by
  simpa using (gaussian_pair_extrema_moments 0 ⟨by norm_num,by norm_num⟩).2.2.2.2
