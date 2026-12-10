/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Domains.Biology.StatisticalGenetics.Paintor

@[expose] public section

namespace WantedExt.Biology.PaintorWanted

/-- **Exact EM update of the PAINTOR annotation coefficients.**
An exact EM update maximizes the posterior-weighted log-prior. -/
def EMStep {J K : ℕ} {m : Fin J → ℕ}
    (a : ∀ j, Fin (m j) → Fin K → Bool)
    (f : ∀ j, (Fin (m j) → Bool) → EuclideanSpace ℝ (Fin (m j)) → ℝ)
    (Z : ∀ j, EuclideanSpace ℝ (Fin (m j))) (cap : ℕ)
    (γold γnew : Option (Fin K) → ℝ) : Prop :=
  IsMaxOn (emObjective a f Z cap γold) Set.univ γnew

end WantedExt.Biology.PaintorWanted
