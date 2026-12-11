/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianShiftMixtureMomentIdentification
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory

example (b : ℝ) (w : NNReal)
    (h : ∀ k ∈ ({2, 4} : Finset ℕ),
      (∫ x : ℝ, ((x + b)^k + (x - b)^k)/2 ∂gaussianReal 0 w) =
        ∫ x : ℝ, ((x + 0)^k + (x - 0)^k)/2 ∂gaussianReal 0 1) :
    b = 0 ∧ w = 1 := by
  have e := ((gaussian_shift_mixture_moment_identification 0 1).2.2.2 b w).mp
    ⟨h 2 (by decide),h 4 (by decide)⟩
  simpa using e
