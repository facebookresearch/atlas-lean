/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MinimalCTMC

/-!
# Tests for the minimal continuous-time Markov chain construction

* The zeroth jump time is zero.
-/

namespace MinimalCTMCTest

open scoped ENNReal
open ProbabilityTheory

example {I : Type*} (ω : (ℕ → I) × (ℕ → ℝ≥0∞)) : minimalCTMCJumpTime ω 0 = 0 := by
  simp [minimalCTMCJumpTime]

end MinimalCTMCTest
