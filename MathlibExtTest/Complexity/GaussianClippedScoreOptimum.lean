/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianClippedScoreOptimum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open ProbabilityTheory MeasureTheory

example (M a b : ℝ) (hM : 0<M) (ha : 0<a) (hb : 0<b) :
    let G := gaussianReal 0 1
    let cal := fun t : ℝ => ∫ x : ℝ,x*min M (max (-M) (t*x)) ∂G
    cal a=cal b → a=b := by
  intro G cal eq; rcases lt_trichotomy a b with lt|same|gt
  · exact ((gaussian_clipped_score_optimum M a hM ha).2.1 b lt).ne eq |>.elim
  · exact same
  · exact ((gaussian_clipped_score_optimum M b hM hb).2.1 a gt).ne eq.symm |>.elim
