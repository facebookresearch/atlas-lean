/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeLevelGaussianQuantizer
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Set MeasureTheory ProbabilityTheory

example : let φ := gaussianPDFReal 0 1
    let gain := fun t a : ℝ => 2*∫ x in Ioi t,(2*a*x-a^2)*φ x
    ∃ t∈Ioo (0:ℝ) 1,∀ a : ℝ,gain 0 a<gain t (2*t) := by
  intro φ gain
  obtain ⟨t,ht,_,all⟩ := three_level_gaussian_quantizer
  refine ⟨t,ht,fun a => ?_⟩
  obtain ⟨le,eq⟩ := all 0 a le_rfl
  exact le.lt_of_ne (fun e => ht.1.ne ((eq.mp e).1))
