/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.PoissonGamma
public import Mathlib.Probability.HasLaw
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Domains.Biology.CompositeMotifSig

@[expose] public section

namespace WantedExt.Biology.CompositeMotifSigWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

/-- The inclusive Poisson upper tail `P(X ≥ k)` for mean `r`.
At `k = 0` it is one; at `k + 1` it is `1 - poissonCDF r k`. -/
noncomputable def poissonTailProbability (r : ℝ≥0) : ℕ → ℝ
  | 0 => 1
  | k + 1 => 1 - poissonCDF r k

end WantedExt.Biology.CompositeMotifSigWanted
