/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.WeightedMedianMendelianRandomization
public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import Domains.Biology.StatisticalGenetics.SimpleMedianMendelianRandomization
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.OrderClosed
public import Domains.Biology.StatisticalGenetics.WeightedMedianMendelianRandomizationWeightedMedianMREstimatorSpec

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.WeightedMedianMendelianRandomizationWanted

open scoped BigOperators
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization (ratioEstimate ivwWeight)
open WantedExt.Biology.StatisticalGenetics.SimpleMedianMendelianRandomizationWanted
  (simpleMedianMREstimator)

/-- The normalized inverse-variance weight of variant `j`: its inverse-variance weight
`ivwWeight bX se j` divided by the total `∑ k, ivwWeight bX se k` over all variants (the
standardized weights `w_j = w'_j / ∑_j w'_j` of Bowden, Davey Smith, Haycock and Burgess, 2016). -/
noncomputable def normalizedIVWWeight {J : ℕ} (bX se : Fin J → ℝ) (j : Fin J) : ℝ :=
  ivwWeight bX se j / ∑ k, ivwWeight bX se k

end WantedExt.Biology.StatisticalGenetics.WeightedMedianMendelianRandomizationWanted
