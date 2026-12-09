/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import WantedExt.Biology.StatisticalGenetics.WeightedMedianMendelianRandomizationWanted
public import MathlibExt.Probability.Distributions.ChiSquare
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Defs.Filter

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.PenalizedWeightedMedianMendelianRandomizationWanted

open scoped BigOperators
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization
  (ratioEstimate ivwWeight ivw)
open WantedExt.Biology.StatisticalGenetics.WeightedMedianMendelianRandomizationWanted
  (weightedMedianMREstimator)
open ProbabilityTheory (chiSquareMeasure)

/-- The heterogeneity statistic of variant `j`, centred on the IVW estimate:
`Q_j = w'_j (β̂_j - β̂_IVW)^2`. -/
noncomputable def heterogeneityStatistic {J : ℕ} (bX bY se : Fin J → ℝ) (j : Fin J) : ℝ :=
  ivwWeight bX se j * (ratioEstimate bX bY j - ivw bX bY se) ^ 2

/-- The upper-tail probability `q_j = P(χ²_1 ≥ Q_j)` of variant `j`'s heterogeneity
statistic under the chi-square law with one degree of freedom. -/
noncomputable def heterogeneityTailProb {J : ℕ} (bX bY se : Fin J → ℝ) (j : Fin J) : ℝ :=
  (chiSquareMeasure 1 (Set.Ici (heterogeneityStatistic bX bY se j))).toReal

/-- The penalty factor `min 1 (20 * q)` applied to a variant whose heterogeneity
upper-tail probability is `q`: it is `1` for `q ≥ 1 / 20` and decays continuously to
`0` as `q` approaches `0`. -/
noncomputable def penaltyFactor (q : ℝ) : ℝ := min 1 (20 * q)

/-- The penalized weight of variant `j`: its inverse-variance weight times its penalty
factor, normalized by the total over all variants. -/
noncomputable def penalizedWeight {J : ℕ} (bX bY se : Fin J → ℝ) (j : Fin J) : ℝ :=
  ivwWeight bX se j * penaltyFactor (heterogeneityTailProb bX bY se j) /
    ∑ k, ivwWeight bX se k * penaltyFactor (heterogeneityTailProb bX bY se k)

/-- **Penalized weighted median Mendelian randomization estimator.** For `J = n + 1 ≥ 1`
variants with single-SNP ratio estimates `β̂_j = ratioEstimate bX bY j` and positive
inverse-variance weights `w'_j = ivwWeight bX se j`, let `β̂_IVW = ivw bX bY se`. Each
variant's heterogeneity statistic, centred on the IVW estimate, is
`Q_j = w'_j (β̂_j - β̂_IVW)^2`, with upper-tail probability `q_j = P(χ²_1 ≥ Q_j)` under
the chi-square law with one degree of freedom. The penalized weights are
`w_j^pen = w'_j min(1, 20 q_j) / ∑_k w'_k min(1, 20 q_k)`, and the penalized weighted
median estimator is the weighted median MR estimator computed from the `β̂_j` with the
weights `w_j^pen`. The permutation `σ` lists the ratio estimates in nondecreasing order
(`horder`), allowing any fixed order among ties, and carries each variant's penalized
weight with its estimate.

Source: J. Bowden, G. Davey Smith, P. C. Haycock, and S. Burgess, "Consistent Estimation in
Mendelian Randomization with Some Invalid Instruments Using a Weighted Median Estimator",
Genetic Epidemiology 40 (2016), 304–314, https://doi.org/10.1002/gepi.21965 (PMC4849733). -/
public def_wanted penalizedWeightedMedianMREstimator {n : ℕ}
    (bX bY se : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1)))
    (hw : ∀ j, 0 < ivwWeight bX se j)
    (horder : Monotone (fun j => ratioEstimate bX bY (σ j))) :
    { x : ℝ // x = weightedMedianMREstimator bX bY (penalizedWeight bX bY se) σ ∧
      (∀ j, 0 < heterogeneityTailProb bX bY se j ∧
        heterogeneityTailProb bX bY se j ≤ 1) ∧
      0 < ∑ k, ivwWeight bX se k *
        penaltyFactor (heterogeneityTailProb bX bY se k) ∧
      (∀ j, 0 < penalizedWeight bX bY se j) ∧
      ∑ j, penalizedWeight bX bY se j = 1 ∧
      (∀ j₁ j₂, 1 / 20 ≤ heterogeneityTailProb bX bY se j₁ →
        1 / 20 ≤ heterogeneityTailProb bX bY se j₂ →
        penalizedWeight bX bY se j₁ / penalizedWeight bX bY se j₂ =
          ivwWeight bX se j₁ / ivwWeight bX se j₂) ∧
      (∀ q, 1 / 20 ≤ q → penaltyFactor q = 1) ∧
      penaltyFactor 0 = 0 ∧ ContinuousAt penaltyFactor 0 }

end WantedExt.Biology.StatisticalGenetics.PenalizedWeightedMedianMendelianRandomizationWanted
