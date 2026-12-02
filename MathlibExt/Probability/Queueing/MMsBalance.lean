/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.BirthDeathBalance

/-!
# Balance weights for the M/M/s queue

For `s` parallel servers, with real arrival rate `λ` and per-server service rate `μ`,
the balance equations have constant birth rate `λ` and death rate `min n s * μ`
in state `n`. This module concerns the balance equations, not process stationarity.
-/

@[expose] public section

namespace ProbabilityTheory

/-- The service completion rate in state `n` for `s` servers, each with rate `μ`. -/
def mmsDeathRate (s : ℕ) (μ : ℝ) (n : ℕ) : ℝ := (min n s : ℕ) * μ

end ProbabilityTheory
