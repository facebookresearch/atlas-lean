/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.PoissonProcess
public import MathlibExt.Probability.Statistics.EstimationRisk
public import MathlibExt.Probability.Statistics.Sufficiency.RaoBlackwell
public import Mathlib.Data.Finset.Card
public import Domains.Biology.RhoDating

@[expose] public section

namespace WantedExt.Biology.RhoDatingWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.EstimationRisk
open scoped BigOperators NNReal

/-- Estimated variance of rho from observed link counts, `(∑ i, w i ^ 2 * l i) / n ^ 2`, with
`w i` the descendant-sample count and `l i` the mutation count of link `i`; this is a statistic,
not a variance operator on random variables. -/
noncomputable def estimatedRhoVariance {k : ℕ} (n : ℕ) (w l : Fin k → ℕ) : ℝ :=
  (∑ i, (w i : ℝ) ^ 2 * (l i : ℝ)) / (n : ℝ) ^ 2

end WantedExt.Biology.RhoDatingWanted
