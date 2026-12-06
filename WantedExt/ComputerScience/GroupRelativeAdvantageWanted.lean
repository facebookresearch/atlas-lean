/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Probability.Moments.Variance

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Cslib.MachineLearning

/-- In outcome supervision, every token receives the advantage of its response. -/
def outcomeTokenAdvantage {Y : Type*} (length : Y → ℕ) (y : Y) (advantage : ℝ)
    (_t : Fin (length y)) : ℝ := advantage

end Cslib.MachineLearning
