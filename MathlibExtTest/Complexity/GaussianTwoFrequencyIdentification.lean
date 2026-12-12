/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianTwoFrequencyIdentification
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory

example (a : ℝ) (v w : NNReal) (t : ℝ) (irr : Irrational t) (ne : v ≠ w) :
    charFun (gaussianReal a v) 1 ≠ charFun (gaussianReal a w) 1 := by
  intro e; exact ne (((gaussian_two_frequency_identification a a v w t irr).1 1 one_ne_zero).mp e).1
