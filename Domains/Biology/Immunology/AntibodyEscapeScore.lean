/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Escape score of a variant in a selection experiment

A library of barcoded protein variants is split into an antibody-selected sample and an
unselected reference sample. For a variant `X`, let `nAb` and `nRef` be its barcode counts in the
two samples and `NAb`, `NRef` the totals. Its **escape score** is the frequency ratio

  `E(X) = F · (nAb / NAb) / (nRef / NRef)`,

with `F > 0` a scaling factor; scores outside `[0, 1]` are truncated to `0` or `1` (Cao et al.
2022, Methods, "Processing of deep mutational scanning data", where the scores of the variants
below the first percentile of the raw ratios and above the 99th are set to `0` and `1`).

This file defines

* `frequencyRatio`: the ratio `(nAb / NAb) / (nRef / NRef)` of the variant's frequencies in the
  two samples, the escape score before scaling;
* `escapeScore`: that ratio times the scaling factor `F`;
* `truncate` and `truncatedEscapeScore`: the truncation of a score to `[0, 1]`, and the escape
  score so truncated; the source cuts at the first and 99th percentiles of the raw ratios of an
  experiment, which are not formalized here, so for a nonnegative score only the cut at `1`
  bites;
* `IsScored`: the filters a variant passes before scoring — a reference count at the minimum or
  above, and measurements of receptor binding and expression at their thresholds or above;
* `siteEscape`: the site-level escape at a residue, the sum of the single-mutation escape scores
  at that site;
* `SiteRetained`: the noise filter on a site, total escape score at least `0.01` and at least `3`
  times the median score of all sites.

The frequency ratio is what makes the score comparable between samples of different sequencing
depth: multiplying a sample's variant and total counts by one nonzero factor leaves it unchanged
(`frequencyRatio_mul_left`, `frequencyRatio_mul_right`), and a variant whose frequency is the same
in both samples scores `1` before scaling (`frequencyRatio_eq_one`).

The scaling factor is fixed from the first and 99th percentiles of the raw ratios of an
experiment, and the single-mutation escape scores that `siteEscape` sums are estimated in the
source by fitting global epistasis models to the variant scores; neither the percentile choice nor
that estimation is formalized here. The median of the site scores is an argument of
`SiteRetained`.

## Conventions

Counts and totals are real numbers, so that a rescaled sample is a sample; nonnegativity and
positivity are hypotheses of the lemmas that need them. Division by zero is `0` in Lean, so a
variant absent from the reference sample, or an empty sample, scores `0`.

## References

* Y. Cao, J. Wang, F. Jian et al., *Omicron escapes the majority of existing SARS-CoV-2
  neutralizing antibodies*, Nature 602 (2022), 657–663, doi:10.1038/s41586-021-04385-3, Methods,
  "Processing of deep mutational scanning data".
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.Immunology.AntibodyEscapeScore

open Finset

/-- **The frequency ratio of a variant** between the antibody-selected and the reference sample:
`(nAb / NAb) / (nRef / NRef)`, where `nAb` and `nRef` are the variant's barcode counts and `NAb`,
`NRef` the totals. It is the escape score before the scaling factor. -/
noncomputable def frequencyRatio (nAb NAb nRef NRef : ℝ) : ℝ :=
  (nAb / NAb) / (nRef / NRef)

/-- **The escape score of a variant**, `E(X) = F · (nAb / NAb) / (nRef / NRef)`: its frequency
ratio between the antibody-selected and the reference sample, times the scaling factor `F` (Cao
et al. 2022). -/
noncomputable def escapeScore (F nAb NAb nRef NRef : ℝ) : ℝ :=
  F * frequencyRatio nAb NAb nRef NRef

/-- **Truncation of a score to `[0, 1]`**: a value below `0` becomes `0` and one above `1`
becomes `1`. -/
noncomputable def truncate (x : ℝ) : ℝ :=
  max 0 (min 1 x)

/-- **The truncated escape score**: the escape score truncated to `[0, 1]`. The source sets the
scores of the variants whose raw ratio is below the first percentile to `0` and those above the
99th percentile to `1`; here the scaling factor `F` and those percentiles are not formalized, so
only the cut at `1` bites, the cut at `0` being vacuous for a nonnegative score. -/
noncomputable def truncatedEscapeScore (F nAb NAb nRef NRef : ℝ) : ℝ :=
  truncate (escapeScore F nAb NAb nRef NRef)

/-- **A variant is scored** when it passes the filters applied before scoring: its reference count
`nRef` is at least the minimum `minRef`, and its measured receptor binding and expression are at
least their thresholds. In the source the variants with ACE2 binding below `-2.35` or RBD
expression below `-1` are removed, the two measurements coming from an earlier study; its own
count threshold, `6`, is a number of reads per barcode, a quantity below the barcode counts
`nAb` and `nRef`, so the minimum reference count of a variant is left as the parameter
`minRef`. -/
def IsScored (minRef nRef minBinding binding minExpression expression : ℝ) : Prop :=
  minRef ≤ nRef ∧ minBinding ≤ binding ∧ minExpression ≤ expression

/-- **The site-level escape at a residue**: the sum of the escape scores `score a` of the single
mutations `a ∈ muts` at that site. -/
noncomputable def siteEscape {M : Type*} (muts : Finset M) (score : M → ℝ) : ℝ :=
  ∑ a ∈ muts, score a

/-- **The noise filter on a site**: a site whose total escape score is `siteScore` is retained
when `siteScore` is at least `0.01` and at least `3` times `medianScore`, the median of the scores
of all sites. -/
def SiteRetained (siteScore medianScore : ℝ) : Prop :=
  1 / 100 ≤ siteScore ∧ 3 * medianScore ≤ siteScore

/-! ### The frequency ratio -/

/-- The frequency ratio as a ratio of counts: `(nAb · NRef) / (nRef · NAb)`, for nonzero
totals. -/
theorem frequencyRatio_eq (nAb nRef : ℝ) {NAb NRef : ℝ} (hAb : NAb ≠ 0) (hRef : NRef ≠ 0) :
    frequencyRatio nAb NAb nRef NRef = nAb * NRef / (nRef * NAb) := by
  unfold frequencyRatio
  rcases eq_or_ne nRef 0 with rfl | hn
  · simp
  · field_simp

/-- The frequency ratio is nonnegative for nonnegative counts and totals. -/
theorem frequencyRatio_nonneg {nAb NAb nRef NRef : ℝ} (h1 : 0 ≤ nAb) (h2 : 0 ≤ NAb)
    (h3 : 0 ≤ nRef) (h4 : 0 ≤ NRef) : 0 ≤ frequencyRatio nAb NAb nRef NRef :=
  div_nonneg (div_nonneg h1 h2) (div_nonneg h3 h4)

/-- **Sequencing depth cancels in the selected sample**: multiplying the variant count and the
total of the antibody-selected sample by one nonzero factor leaves the frequency ratio
unchanged. -/
theorem frequencyRatio_mul_left {c : ℝ} (hc : c ≠ 0) (nAb NAb nRef NRef : ℝ) :
    frequencyRatio (c * nAb) (c * NAb) nRef NRef = frequencyRatio nAb NAb nRef NRef := by
  unfold frequencyRatio
  rw [mul_div_mul_left _ _ hc]

/-- **Sequencing depth cancels in the reference sample**: multiplying the variant count and the
total of the reference sample by one nonzero factor leaves the frequency ratio unchanged. -/
theorem frequencyRatio_mul_right {c : ℝ} (hc : c ≠ 0) (nAb NAb nRef NRef : ℝ) :
    frequencyRatio nAb NAb (c * nRef) (c * NRef) = frequencyRatio nAb NAb nRef NRef := by
  unfold frequencyRatio
  rw [mul_div_mul_left _ _ hc]

/-- **A variant of unchanged frequency has ratio `1`**: if its frequency in the selected sample
equals its nonzero frequency in the reference sample, the frequency ratio is `1`. -/
theorem frequencyRatio_eq_one {nAb NAb nRef NRef : ℝ} (h : nAb / NAb = nRef / NRef)
    (h0 : nRef / NRef ≠ 0) : frequencyRatio nAb NAb nRef NRef = 1 := by
  rw [frequencyRatio, h, div_self h0]

/-- The frequency ratio is monotone in the variant's count in the selected sample. -/
theorem frequencyRatio_mono {nAb nAb' NAb nRef NRef : ℝ} (h : nAb ≤ nAb') (hAb : 0 ≤ NAb)
    (h3 : 0 ≤ nRef) (h4 : 0 ≤ NRef) :
    frequencyRatio nAb NAb nRef NRef ≤ frequencyRatio nAb' NAb nRef NRef :=
  div_le_div_of_nonneg_right (by gcongr) (div_nonneg h3 h4)

/-- A variant absent from the reference sample scores `0`, since division by zero is `0`. -/
theorem frequencyRatio_of_reference_eq_zero (nAb NAb NRef : ℝ) :
    frequencyRatio nAb NAb 0 NRef = 0 := by
  simp [frequencyRatio]

/-! ### The escape score -/

/-- The escape score is nonnegative for a nonnegative scaling factor and nonnegative counts and
totals. -/
theorem escapeScore_nonneg {F nAb NAb nRef NRef : ℝ} (hF : 0 ≤ F) (h1 : 0 ≤ nAb) (h2 : 0 ≤ NAb)
    (h3 : 0 ≤ nRef) (h4 : 0 ≤ NRef) : 0 ≤ escapeScore F nAb NAb nRef NRef :=
  mul_nonneg hF (frequencyRatio_nonneg h1 h2 h3 h4)

/-- With a positive scaling factor, the escape score orders variants as their frequency ratios
do. -/
theorem escapeScore_le_escapeScore_iff {F : ℝ} (hF : 0 < F)
    (nAb NAb nRef NRef nAb' NAb' nRef' NRef' : ℝ) :
    escapeScore F nAb NAb nRef NRef ≤ escapeScore F nAb' NAb' nRef' NRef' ↔
      frequencyRatio nAb NAb nRef NRef ≤ frequencyRatio nAb' NAb' nRef' NRef' :=
  mul_le_mul_iff_of_pos_left hF

/-- The escape score, like the frequency ratio, does not change when the selected sample's counts
are multiplied by one nonzero factor. -/
theorem escapeScore_mul_left {c : ℝ} (hc : c ≠ 0) (F nAb NAb nRef NRef : ℝ) :
    escapeScore F (c * nAb) (c * NAb) nRef NRef = escapeScore F nAb NAb nRef NRef := by
  rw [escapeScore, escapeScore, frequencyRatio_mul_left hc]

/-! ### Truncation -/

/-- A truncated value lies in `[0, 1]`. -/
theorem truncate_mem_Icc (x : ℝ) : truncate x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Truncation leaves a value of `[0, 1]` as it is. -/
theorem truncate_eq_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : truncate x = x := by
  rw [truncate, min_eq_right h1, max_eq_right h0]

/-- A value at most `0` is truncated to `0`. -/
theorem truncate_eq_zero {x : ℝ} (h : x ≤ 0) : truncate x = 0 := by
  rw [truncate, min_eq_right (h.trans zero_le_one), max_eq_left h]

/-- A value at least `1` is truncated to `1`. -/
theorem truncate_eq_one {x : ℝ} (h : 1 ≤ x) : truncate x = 1 := by
  rw [truncate, min_eq_left h, max_eq_right zero_le_one]

/-- Truncation is monotone. -/
theorem truncate_mono : Monotone truncate := fun _ _ h => by
  unfold truncate
  gcongr

/-- The truncated escape score lies in `[0, 1]`. -/
theorem truncatedEscapeScore_mem_Icc (F nAb NAb nRef NRef : ℝ) :
    truncatedEscapeScore F nAb NAb nRef NRef ∈ Set.Icc (0 : ℝ) 1 :=
  truncate_mem_Icc _

/-- Truncation leaves an escape score of `[0, 1]` as it is. -/
theorem truncatedEscapeScore_eq_escapeScore {F nAb NAb nRef NRef : ℝ}
    (h0 : 0 ≤ escapeScore F nAb NAb nRef NRef) (h1 : escapeScore F nAb NAb nRef NRef ≤ 1) :
    truncatedEscapeScore F nAb NAb nRef NRef = escapeScore F nAb NAb nRef NRef :=
  truncate_eq_self h0 h1

/-- With a positive scaling factor, the truncated escape score is monotone in the frequency
ratio. -/
theorem truncatedEscapeScore_mono {F : ℝ} (hF : 0 < F)
    {nAb NAb nRef NRef nAb' NAb' nRef' NRef' : ℝ}
    (h : frequencyRatio nAb NAb nRef NRef ≤ frequencyRatio nAb' NAb' nRef' NRef') :
    truncatedEscapeScore F nAb NAb nRef NRef ≤ truncatedEscapeScore F nAb' NAb' nRef' NRef' :=
  truncate_mono ((escapeScore_le_escapeScore_iff hF _ _ _ _ _ _ _ _).2 h)

/-! ### Sites -/

/-- The site-level escape is nonnegative when the single-mutation scores are. -/
theorem siteEscape_nonneg {M : Type*} {muts : Finset M} {score : M → ℝ}
    (h : ∀ a ∈ muts, 0 ≤ score a) : 0 ≤ siteEscape muts score :=
  sum_nonneg h

/-- The site-level escape at a site with one scored mutation is that mutation's score. -/
theorem siteEscape_singleton {M : Type*} (a : M) (score : M → ℝ) :
    siteEscape {a} score = score a :=
  sum_singleton _ _

/-- A site with no scored mutation has site-level escape `0`. -/
theorem siteEscape_empty {M : Type*} (score : M → ℝ) : siteEscape ∅ score = 0 :=
  sum_empty

/-- A retained site has escape score at least `0.01`, so in particular a positive one. -/
theorem siteRetained_pos {siteScore medianScore : ℝ} (h : SiteRetained siteScore medianScore) :
    0 < siteScore :=
  lt_of_lt_of_le (by norm_num) h.1

/-- A retained site's score exceeds the median of all site scores, when that median is
positive. -/
theorem siteRetained_median_lt {siteScore medianScore : ℝ} (h : SiteRetained siteScore medianScore)
    (hm : 0 < medianScore) : medianScore < siteScore :=
  lt_of_lt_of_le (by linarith : medianScore < 3 * medianScore) h.2

end Domains.Biology.Immunology.AntibodyEscapeScore
