/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionPower
public import MathlibExt.Probability.Distributions.PoissonBinomial
import MathlibExt.Probability.Distributions.BinomialTail

/-!
# False-positive rate of a k-of-n variant call rule

Under a no-tumour-DNA probability law, model the `n` assay calls at one time point by
independent, measurable Bernoulli variables with outcomes `0, 1` and common parameter
`0 < p < 1`. Requiring at least `k` positive calls gives the binomial upper tail as the
sample-level false-positive rate, not a posterior error probability. The tail strictly
decreases in `k` on `[1, n]`, strictly increases in panel size on `[k - 1, ∞)` for `k ≥ 1`,
and strictly increases in `p` on `(0, 1)` when `1 ≤ k ≤ n`.

## References

- Christopher Abbosh, Nicolai J. Birkbak, Gareth A. Wilson et al., *Phylogenetic ctDNA analysis
  depicts early-stage lung cancer evolution*, Nature 545 (2017), 446–451, Methods,
  “Plasma SNV calling algorithm,” and Extended Data Fig. 1b. The independence and common-
  probability assumptions are the binomial idealization of this assay rule.
-/

namespace Domains.Biology.CancerGenomics.VariantPanelFalsePositives

open Finset MeasureTheory ProbabilityTheory MetaMathlibExt.BinomialTail
open MathlibExt.Biology.CancerGenomics.DetectionPower

/-- **Agreement of the two binomial tails.** For all `n`, `k` and real `p`, the detection-power
upper tail equals `binomTail n k p`; the sums use the same terms with half-open and closed
integer intervals, respectively. -/
public theorem upperTail_eq_binomTail (n k : ℕ) (p : ℝ) :
    upperTail n p k = binomTail n k p := by
  have interval : Ico k (n + 1) = Icc k n := Ico_succ_right_eq_Icc k n
  simp only [upperTail, binomTail, interval, binomPmf]

/-- **False-positive rate of a k-of-n variant call rule.** Under the probability measure `μ₀`
conditional on no tumour DNA, let `call` be `n` independent measurable `0`/`1` assay calls at
one time point, each with Bernoulli law of common positive-call probability `0 < p < 1`.
The rate for requiring at least `k` positives is the real probability of that event, equal to
`upperTail n p k`. The endpoint values follow from `upperTail_zero` and `upperTail_eq_zero`:
`1` at `k = 0` and `0` for `n < k`. The tail is strictly decreasing in the required count on
`[1, n]`, strictly increasing in the panel size `m ≥ k - 1` for fixed
`k ≥ 1`, and strictly increasing in the per-assay probability on `(0, 1)` for `1 ≤ k ≤ n`.
The input `p` represents the rate after per-assay threshold calibration, not the posterior
probability that an observed positive sample call is false.

Source: Abbosh et al., *Phylogenetic ctDNA analysis depicts early-stage lung cancer evolution*,
Nature 545 (2017), 446–451, Methods “Plasma SNV calling algorithm” and Extended Data Fig. 1b.
The tail identity and strict comparisons are for the independent, common-rate model. -/
public theorem variant_panel_false_positive_rate {Ω : Type*} [MeasurableSpace Ω]
    {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀] {n : ℕ} {p : ℝ}
    (call : Fin n → Ω → ℕ) (hp : p ∈ Set.Ioo 0 1) (hmeas : ∀ i, Measurable (call i))
    (hlaw : ∀ i, HasLaw (call i) (bernoulliMeasure 1 0 ⟨p, Set.Ioo_subset_Icc_self hp⟩) μ₀)
    (hind : iIndepFun call μ₀) (k : ℕ) :
    μ₀.real {ω | k ≤ ∑ i, call i ω} = upperTail n p k ∧
      StrictAntiOn (fun j ↦ upperTail n p j) (Set.Icc 1 n) ∧
      (1 ≤ k → StrictMonoOn (fun m ↦ upperTail m p k) (Set.Ici (k - 1))) ∧
      (1 ≤ k → k ≤ n → StrictMonoOn (fun q ↦ upperTail n q k) (Set.Ioo 0 1)) := by
  have hbern (i : Fin n) : IsBernoulliRV (call i) μ₀ p :=
    ⟨Set.Ioo_subset_Icc_self hp, hlaw i⟩
  simp only [upperTail_eq_binomTail]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (measure_le_sum_eq_poissonBinomialTail hbern hind hmeas k).trans
      (poissonBinomialTail_const n k p)
  · exact (strictAntiOn_binomTail_cutoff n hp).mono fun _ hj ↦ hj.2.trans (Nat.le_succ n)
  · exact fun hk ↦ strictMonoOn_binomTail_trials hk hp
  · exact fun hk hkn ↦ (strictMonoOn_binomTail hk hkn).mono Set.Ioo_subset_Icc_self

end Domains.Biology.CancerGenomics.VariantPanelFalsePositives
