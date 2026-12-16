/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import Domains.Biology.StatisticalGenetics.WeightedMedianMendelianRandomization
public import MathlibExt.Probability.Distributions.ChiSquare
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Order.Lattice

/-!
# The penalized weighted median Mendelian randomization estimator

Heterogeneity statistics centred on the inverse-variance-weighted estimate, their upper-tail
probabilities under the chi-square law with one degree of freedom, the penalty factor, the
penalized weights, and the penalized weighted median estimator of Bowden, Davey Smith, Haycock and
Burgess (2016). The declarations keep the names they had in
`WantedExt.Biology.StatisticalGenetics.PenalizedWeightedMedianMendelianRandomizationWanted`.

## Main statements

* `penalizedWeight_spec`: the upper-tail probabilities lie in `(0, 1]`, the normalizer is
  positive, the penalized weights are positive and sum to `1`, variants whose upper-tail
  probability is at least `1 / 20` keep the ratio of their inverse-variance weights, and the
  penalty factor is `1` from `1 / 20` on, `0` at `0` and continuous at `0`.
* `penalizedWeightedMedianMREstimator`: the estimator, with these properties.

## Implementation notes

* `penalizedWeightedMedianMREstimator` keeps the placeholder's statement, which assumes that the
  permutation sorts the ratio estimates; the properties do not use that assumption, and
  `penalizedWeight_spec` states them without it.

## References

* [J. Bowden, G. Davey Smith, P. C. Haycock and S. Burgess, *Consistent Estimation in Mendelian
  Randomization with Some Invalid Instruments Using a Weighted Median
  Estimator*][bowden2016weighted]
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.PenalizedWeightedMedianMendelianRandomizationWanted

open scoped BigOperators
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization
  (ratioEstimate ivwWeight ivw)
open WantedExt.Biology.StatisticalGenetics.WeightedMedianMendelianRandomizationWanted
  (weightedMedianMREstimator)
open ProbabilityTheory (chiSquareMeasure isProbabilityMeasure_chiSquareMeasure gammaMeasure
  gammaPDF gammaPDFReal_pos measurable_gammaPDF)
open MeasureTheory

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

/-- Every closed upper half-line `[c, ∞)` has positive chi-square measure with one degree of
freedom. -/
private theorem chiSquareMeasure_one_Ici_pos (c : ℝ) : 0 < chiSquareMeasure 1 (Set.Ici c) := by
  rw [ProbabilityTheory.chiSquareMeasure, gammaMeasure, withDensity_apply _ measurableSet_Ici]
  have hsub : Set.Ioi (max c 0) ⊆ Set.Ici c := fun x hx => (le_max_left c 0).trans (le_of_lt hx)
  refine lt_of_lt_of_le ?_ (lintegral_mono_set hsub)
  rw [setLIntegral_pos_iff (measurable_gammaPDF _ _)]
  have hsupp : Set.Ioi (max c 0) ⊆
      Function.support (gammaPDF (((1 : ℕ) : ℝ) / 2) (1 / 2)) ∩ Set.Ioi (max c 0) := by
    intro x hx
    refine ⟨?_, hx⟩
    have hx0 : 0 < x := lt_of_le_of_lt (le_max_right c 0) hx
    simp only [Function.mem_support, gammaPDF, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact gammaPDFReal_pos (by norm_num) (by norm_num) hx0
  refine lt_of_lt_of_le ?_ (measure_mono hsupp)
  rw [Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- **Penalized weights.** Let $J = n + 1 \ge 1$ genetic variants have estimated associations
$\hat\gamma_j$ with the exposure and $\hat\Gamma_j$ with the outcome, the latter with standard
error $\sigma_j$. Let $\hat\beta_j = \hat\Gamma_j / \hat\gamma_j$ be the ratio estimates,
$w'_j = \hat\gamma_j^2 / \sigma_j^2$ the inverse-variance weights, assumed positive, and
$\hat\beta_{\mathrm{IVW}} = \sum_j \hat\gamma_j \hat\Gamma_j \sigma_j^{-2} / \sum_j w'_j$ the
inverse-variance-weighted estimate. Let $Q_j = w'_j (\hat\beta_j - \hat\beta_{\mathrm{IVW}})^2$,
let $q_j = \mathbb{P}(\chi^2_1 \ge Q_j)$ be its upper-tail probability under the chi-square law
with one degree of freedom, let $f(q) = \min(1, 20 q)$ for real $q$, and let
$w_j^{\mathrm{pen}} = w'_j f(q_j) / \sum_k w'_k f(q_k)$. Then:
* $0 < q_j \le 1$ for every $j$;
* $\sum_k w'_k f(q_k) > 0$;
* $w_j^{\mathrm{pen}} > 0$ for every $j$, and $\sum_j w_j^{\mathrm{pen}} = 1$;
* if $q_{j_1} \ge 1/20$ and $q_{j_2} \ge 1/20$, then
  $w_{j_1}^{\mathrm{pen}} / w_{j_2}^{\mathrm{pen}} = w'_{j_1} / w'_{j_2}$;
* $f(q) = 1$ for every real $q \ge 1/20$, $f(0) = 0$, and $f$ is continuous at $0$.

Source: derived here, for the penalized weights of [J. Bowden, G. Davey Smith, P. C. Haycock and
S. Burgess, *Consistent Estimation in Mendelian Randomization with Some Invalid Instruments Using a
Weighted Median Estimator* (Methods, Penalized Weighted Median Estimator)][bowden2016weighted]. -/
theorem penalizedWeight_spec {n : ℕ} (bX bY se : Fin (n + 1) → ℝ)
    (hw : ∀ j, 0 < ivwWeight bX se j) :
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
      penaltyFactor 0 = 0 ∧ ContinuousAt penaltyFactor 0 := by
  have := isProbabilityMeasure_chiSquareMeasure (p := 1) one_pos
  have hq : ∀ j, 0 < heterogeneityTailProb bX bY se j ∧ heterogeneityTailProb bX bY se j ≤ 1 :=
    fun j => ⟨ENNReal.toReal_pos (chiSquareMeasure_one_Ici_pos _).ne' (measure_ne_top _ _),
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)⟩
  have hone : ∀ q : ℝ, 1 / 20 ≤ q → penaltyFactor q = 1 := fun q hq =>
    min_eq_left (by linarith)
  have hf : ∀ k, 0 < ivwWeight bX se k * penaltyFactor (heterogeneityTailProb bX bY se k) :=
    fun k => mul_pos (hw k) (lt_min one_pos (by linarith [(hq k).1]))
  have hZ : 0 < ∑ k, ivwWeight bX se k * penaltyFactor (heterogeneityTailProb bX bY se k) :=
    Finset.sum_pos (fun k _ => hf k) Finset.univ_nonempty
  refine ⟨hq, hZ, fun j => div_pos (hf j) hZ, ?_, fun j₁ j₂ h₁ h₂ => ?_, hone, ?_, ?_⟩
  · simp only [penalizedWeight]
    rw [← Finset.sum_div]
    exact div_self hZ.ne'
  · simp only [penalizedWeight, hone _ h₁, hone _ h₂, mul_one]
    field_simp [hZ.ne', (hw j₂).ne']
  · simp [penaltyFactor]
  · exact (continuous_const.min (continuous_const.mul continuous_id)).continuousAt

-- `penalizedWeight_spec` states the properties below without the ordering hypothesis `horder`,
-- which this statement keeps as the placeholder states it.
set_option linter.unusedVariables false in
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
@[nolint unusedArguments]
public noncomputable def penalizedWeightedMedianMREstimator {n : ℕ}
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
      penaltyFactor 0 = 0 ∧ ContinuousAt penaltyFactor 0 } :=
  ⟨weightedMedianMREstimator bX bY (penalizedWeight bX bY se) σ, rfl,
    penalizedWeight_spec bX bY se hw⟩

end WantedExt.Biology.StatisticalGenetics.PenalizedWeightedMedianMendelianRandomizationWanted
