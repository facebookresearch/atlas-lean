/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.DetectionPower
public import MathlibExt.Probability.Distributions.BinomialTail
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic

/-!
# False-positive rate of a k-of-n variant call rule

At one time point, `n` patient-specific single-nucleotide variant assays are run on cell-free
DNA. Under the null hypothesis of no tumour DNA, the assays are modelled as independent, each
called positive with probability `p ∈ (0, 1)` (the per-assay false-positive rate, fixed by a
confidence threshold calibrated against negative control samples). The sample is called
positive for circulating tumour DNA when at least `k` assays are positive, and its
false-positive rate is the binomial upper tail
`FPR(k, n, p) = ∑_{i=k}^{n} C(n, i) p^i (1-p)^{n-i}` (`falsePositiveRate`). For `1 ≤ k ≤ n`
and `p ∈ (0, 1)` it is strictly decreasing in `k`, strictly increasing in the panel size `n`
(for `n ≥ k - 1` with fixed `k ≥ 1`), and strictly increasing in `p`. Consequently, holding
the sample-level false-positive rate at a target while enlarging the panel requires decreasing
`p` (tightening the per-assay threshold) or increasing `k`.

## References

* C. Abbosh et al., *Phylogenetic ctDNA analysis depicts early-stage lung cancer evolution*,
  Nature 545 (2017), 446–451, Methods, "Plasma SNV calling algorithm", and Extended Data
  Fig. 1b, <https://doi.org/10.1038/nature22364>.
-/

@[expose] public section

namespace WantedExt.Biology.KOfNVariantCallWanted

open MeasureTheory ProbabilityTheory MathlibExt.Biology.CancerGenomics.DetectionPower

/-- The sample-level false-positive rate
`FPR(k, n, p) = ∑_{i=k}^{n} C(n, i) p^i (1-p)^{n-i}` of the rule calling a sample positive
when at least `k` of `n` independent assays are positive, each with per-assay false-positive
rate `p` under the no-tumour-DNA null hypothesis (`upperTail n p k`). This is a panel-level
rate under the null, not the posterior probability that an observed positive call is spurious.

Source: Abbosh et al., Nature 545 (2017), 446–451, Methods, "Plasma SNV calling algorithm",
and Extended Data Fig. 1b, <https://doi.org/10.1038/nature22364>. -/
def falsePositiveRate (k n : ℕ) (p : ℝ) : ℝ := upperTail n p k

/-- **False-positive rate of a k-of-n variant call rule** (Abbosh et al., Nature 545 (2017),
Methods, "Plasma SNV calling algorithm", and Extended Data Fig. 1b): for `1 ≤ k ≤ n` and
`p ∈ (0, 1)`, the probability that at least `k` of `n` independent Bernoulli(`p`) assays are
positive is the sample-level false-positive rate `FPR(k, n, p)` (`falsePositiveRate`), which
is strictly decreasing in the required count `k` on `[1, n]`, strictly increasing in the
panel size on `[k - 1, ∞)` for fixed `k ≥ 1`, and strictly increasing in the per-assay rate
`p` on `(0, 1)`; moreover, a larger panel with the same sample-level rate has a smaller
per-assay rate or a larger required count. -/
public theorem_wanted false_positive_rate_strict_mono (k n : ℕ) (p : ℝ)
    (hp : p ∈ Set.Ioo 0 1) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : Fin n → Ω → Bool),
        (∀ i, Measurable (ξ i)) →
        iIndepFun ξ P →
        (∀ i, P.real {ω | ξ i ω = true} = p) →
        P.real {ω | k ≤ (Finset.univ.filter (fun i => ξ i ω = true)).card} =
          falsePositiveRate k n p) ∧
      StrictAntiOn (fun j ↦ falsePositiveRate j n p) (Set.Icc 1 n) ∧
      StrictMonoOn (fun m ↦ falsePositiveRate k m p) (Set.Ici (k - 1)) ∧
      StrictMonoOn (fun q ↦ falsePositiveRate k n q) (Set.Ioo 0 1) ∧
      (∀ k' n' : ℕ, ∀ p' : ℝ, p' ∈ Set.Ioo 0 1 → 1 ≤ k' → k' ≤ n' → n < n' →
        falsePositiveRate k n p = falsePositiveRate k' n' p' → p' < p ∨ k < k')

end WantedExt.Biology.KOfNVariantCallWanted
