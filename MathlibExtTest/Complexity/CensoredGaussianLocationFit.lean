/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CensoredGaussianLocationFit
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real ProbabilityTheory

example (t y : ℝ) :
    ∃ m<y,∀ s : ℝ,(y*s-s^2/2+log (cdf (gaussianReal 0 1) (t-s)))+(s-m)^2/2≤
      y*m-m^2/2+log (cdf (gaussianReal 0 1) (t-m)) := by
  obtain ⟨m,_,_,_,lt,gap,_⟩ := (censored_gaussian_location_fit 1 1 t y).1 (by decide)
  refine ⟨m,lt.mpr (by decide),?_⟩; intro s
  have h := gap s; norm_num at h; linarith only [h]
