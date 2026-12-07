/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.PedigreeSiteRate

/-! # Pedigree-based per-site mutation rate estimator -/

@[expose] public section

namespace WantedExt.Biology.PedigreeMutationRateWanted

open Domains.Biology.StatisticalGenetics.PedigreeSiteRate

open Classical in
/-- A diploid parent–offspring trio reports `n` candidate de novo mutations, of which
`falsePositives` are false calls. `fdr` is their fraction (zero by convention if `n = 0`).
`callable` contains the haploid sites surviving site and individual filters, and `cg` is its
cardinality. At fixed trio depths, `pass s` is the conditional probability that a true mutation
at site `s` passes the remaining candidate filters; it is zero outside the callable mask.
The mean conditional loss on the mask is `fnr`. The per-site, per-generation rate `siteRate`
is the same at callable and non-callable genomic sites, permitting extrapolation outside the
callable region. This assumption does not equate maternal and paternal mutation probabilities.
The two transmitted genomic copies give the factor two in the denominator. The estimate is
`n (1 − fdr) / (2 cg (1 − fnr))`, equivalently `n (1 − fdr) / (2 ∑ s, pass s)`.
Perfect detection at `L` callable sites gives denominator `2L` in both forms.

The inherited panel has opposite homozygous parents and a heterozygous offspring: genotypes
in `Fin 3` count alternate copies. Its fraction outside the accepted allelic-balance interval
estimates that filter's false-negative rate. The interval may include or exclude its endpoints.
Using this panel loss for new mutations requires comparable filter behavior. The formulas
specify an estimator, without asserting equality to the underlying rate or unbiasedness
of estimated corrections. Nonempty callable and panel sets and
`fnr < 1` ensure the displayed ratios have positive denominators.

Source: L. A. Bergeron et al., "The Mutationathon highlights the importance of reaching
standardization in estimates of pedigree-based germline mutation rates", eLife 11 (2022),
e73577, https://doi.org/10.7554/eLife.73577, Results, "Step 5: Mutation rate estimation",
"Callable genome", and "Assessing false-negatives". -/
public theorem_wanted pedigreeRate_estimation {S : Type*} [DecidableEq S]
    (genome callable : Finset S) (hcallable : callable ⊆ genome)
    (hc : callable.Nonempty) (n falsePositives cg : ℕ)
    (hfalse : falsePositives ≤ n) (hcg : cg = callable.card)
    (fdr fnr : unitInterval) (hfdr : (fdr : ℝ) = (falsePositives : ℝ) / n)
    (pass : S → unitInterval)
    (hoff : ∀ s ∈ genome, s ∉ callable → pass s = 0)
    (hfnr : fnr = residualFNR callable pass) (hloss : fnr < 1)
    (siteRate : S → unitInterval) (rate : unitInterval)
    (hcomparable : ∀ s ∈ genome, siteRate s = rate)
    (panel : Finset S) (hpanel : panel ⊆ genome) (hp : panel.Nonempty)
    (parent₁ parent₂ offspring : S → Fin 3)
    (hinherited : ∀ s ∈ panel,
      ((parent₁ s = 0 ∧ parent₂ s = 2) ∨ (parent₁ s = 2 ∧ parent₂ s = 0)) ∧
        offspring s = 1)
    (balance : S → unitInterval) (accepted : Set unitInterval)
    (hinterval : Set.OrdConnected accepted) :
    (cg : ℝ) * (1 - (fnr : ℝ)) = ∑ s ∈ genome, (pass s : ℝ) ∧
    estimate n fdr genome pass =
      some ((n : ℝ) * (1 - (fdr : ℝ)) / (2 * cg * (1 - (fnr : ℝ)))) ∧
    estimate n fdr genome pass =
      some ((n : ℝ) * (1 - (fdr : ℝ)) / (2 * ∑ s ∈ genome, (pass s : ℝ))) ∧
    (panelFailureFraction panel balance accepted).map (fun loss => (loss : ℝ)) =
      some (((panel.filter fun s => balance s ∉ accepted).card : ℝ) / panel.card) ∧
    (∀ L : ℕ, cg = L → (∀ s ∈ callable, pass s = 1) →
      fnr = 0 ∧
      (2 * ∑ s ∈ genome, (pass s : ℝ)) = 2 * L ∧
      estimate n fdr genome pass =
        some ((n : ℝ) * (1 - (fdr : ℝ)) / (2 * L)))

end WantedExt.Biology.PedigreeMutationRateWanted
