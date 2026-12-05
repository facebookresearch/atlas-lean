/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Dirichlet process: conjugacy

`MathlibExt.Probability.DirichletProcess` defines the Dirichlet process by Sethuraman's
stick-breaking construction. This module re-exports the finite-dimensional marginals theorem
(`map_dirichletProcess_partition`) from `MathlibExt.Probability.DirichletProcessMarginals` and
records Ferguson's conjugacy as a wanted result.

* **Conjugacy** (Ferguson 1973, Theorem 1): given observations `x₀, …, x_{n-1}`, the posterior
  of `G` is `DP(α + n, (α H + ∑ᵢ δ_{xᵢ}) / (α + n))`. We state it as the disintegration of the
  joint law of `(G, X₀, …, X_{n-1})` over the marginal law of the observations
  (`setLIntegral_dirichletProcess_prod`).

Sources: T. S. Ferguson, "A Bayesian analysis of some nonparametric problems", Ann. Statist. 1
(1973) 209–230; J. Sethuraman, "A constructive definition of Dirichlet priors", Statist.
Sinica 4 (1994) 639–650.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BlackwellMacQueen
public import MathlibExt.Probability.DirichletProcessMarginals
public import MathlibExt.Probability.DirichletProcessMoments
public import MathlibExt.Probability.Distributions.Dirichlet

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {X : Type*} [MeasurableSpace X]

/-- **Ferguson's conjugacy** (Ferguson 1973, Theorem 1): given `n` observations `xs` from
`G ∼ DP(α, H)`, the posterior of `G` is `DP(α + n, (α H + ∑ᵢ δ_{xsᵢ}) / (α + n))`. Stated as
the disintegration `P(G ∈ S, X₀ ∈ A₀, …) = ∫_{∏ Aᵢ} DP(α + n, posterior base)(S) dP(xs)` over
the urn law of the observations. -/
theorem_wanted setLIntegral_dirichletProcess_prod (α : ℝ) (hα : 0 < α) (H : Measure X)
    [IsProbabilityMeasure H] {n : ℕ} (A : Fin n → Set X) (hA : ∀ i, MeasurableSet (A i))
    {S : Set (Measure X)} (hS : MeasurableSet S) :
    ∫⁻ ν in S, ∏ i, ν (A i) ∂dirichletProcess α hα H =
      ∫⁻ xs in Set.univ.pi A,
        (haveI := isProbabilityMeasure_polyaUrnPredictive hα (H := H) xs;
          dirichletProcess (α + n) (add_pos_of_pos_of_nonneg hα n.cast_nonneg)
            (polyaUrnPredictive α H xs)) S ∂blackwellMacQueen α H n

end ProbabilityTheory
