/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MidpointMedian
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Escape score of a variant in a selection experiment

A library of barcoded protein variants is split into an antibody-selected sample and an
unselected reference sample. A variant `X` has barcode counts `n_ab` and `n_ref` in the two
samples, whose totals are `N_ab` and `N_ref`. Its raw escape ratio is the ratio
`(n_ab / N_ab) / (n_ref / N_ref)` of its frequencies, and its escape score is that ratio scaled
by a constant `F > 0` and truncated to `[0, 1]` (Cao et al. 2022, Methods). Site-level escape at
a residue is the sum of the escape scores of the single mutations at that residue, and a site is
retained by the noise filter when its site escape is at least `1/100` and at least three times
the median site escape.

## Main definitions

* `rawEscapeRatio`, the ratio of the frequency of a variant in the selected sample to its
  frequency in the reference sample;
* `escapeScore`, the raw ratio scaled by `F` and truncated to `[0, 1]`;
* `siteEscapeScore`, the sum of the escape scores of the mutations at a residue;
* `IsRetainedSite`, the noise filter on a residue.

## Main results

* `escapeScore_mem_Icc` and `escapeScore_cases`: the escape score lies in `[0, 1]`; it is the
  scaled ratio when that lies in `[0, 1]`, and `0` or `1` outside.

## Implementation notes

The source computes the escape score from the numbers of detected barcodes of a variant and the
totals of the two libraries, with `F` "calculated from the first and 99th percentiles of raw
escape fraction ratios"; `rawEscapeRatio` and `escapeScore` take any real counts, totals and `F`,
with Lean's `x / 0 = 0`. How `F` is obtained from the two percentiles, which variants are
discarded before scoring, and how single-mutation escape scores are estimated from the variant
scores are procedures of the experiment, and are not formalized here.

The median of `IsRetainedSite` is `Multiset.midpointMedian`, the average of the two middle
values of the sorted sample, which is the convention of R's `median`; the source's filter is
applied to the site escape scores of one antibody.

## References

* Y. Cao, J. Wang, F. Jian, et al., *Omicron escapes the majority of existing SARS-CoV-2
  neutralizing antibodies*, Nature 602 (2022), 657–663,
  <https://doi.org/10.1038/s41586-021-04385-3>, Methods, "Processing of deep mutational scanning
  data" and "Antibody clustering".
-/

@[expose] public section

open Finset

namespace Domains.Biology.Immunology.AntibodyEscapeScore

/-- **Raw escape ratio of a variant.** For real numbers `nab`, `Nab`, `nref` and `Nref`,

  `rawEscapeRatio nab Nab nref Nref = (nab / Nab) / (nref / Nref)`,

with Lean's `x / 0 = 0`.

Source: introduced here, for the ratio of frequencies in the escape score of Y. Cao, J. Wang,
F. Jian, et al., Nature 602 (2022), 657–663 (Methods, "Processing of deep mutational scanning
data"), which is stated there for the numbers `n_{X,ab}` and `n_{X,ref}` of detected barcodes of
a variant `X` and the total numbers `N_ab` and `N_ref` of barcodes in the antibody-selected and
reference libraries. -/
noncomputable def rawEscapeRatio (nab Nab nref Nref : ℝ) : ℝ :=
  (nab / Nab) / (nref / Nref)

/-- **Escape score of a variant.** For real numbers `F`, `nab`, `Nab`, `nref` and `Nref`,

  `escapeScore F nab Nab nref Nref = min 1 (max 0 (F * rawEscapeRatio nab Nab nref Nref))`,

the raw escape ratio scaled by `F` and truncated to `[0, 1]`.

Source: introduced here, for the escape score of Y. Cao, J. Wang, F. Jian, et al., Nature 602
(2022), 657–663 (Methods, "Processing of deep mutational scanning data"), which is stated there
as `F × (n_{X,ab} / N_ab) / (n_{X,ref} / N_ref)` for barcode counts, with `F` "a scaling factor
to transform raw escape fraction ratios to the 0–1 range" that "is calculated from the first and
99th percentiles of raw escape fraction ratios", scores outside those percentiles being "set to
zero or one". -/
noncomputable def escapeScore (F nab Nab nref Nref : ℝ) : ℝ :=
  min 1 (max 0 (F * rawEscapeRatio nab Nab nref Nref))

/-- **Site escape score.** For a finite set `muts m` of mutations at each residue `m` and escape
scores `E`,

  `siteEscapeScore muts E m = ∑ i ∈ muts m, E i`.

Source: introduced here, for the site escape score of Y. Cao, J. Wang, F. Jian, et al., Nature
602 (2022), 657–663 (Methods, "Antibody clustering"), where the entry `A_{nm}` of the escape
matrix "refers to the total escape score of all kinds of mutations on site `m` of antibody `n`",
for the single-mutation escape scores estimated there from the variant escape scores. -/
noncomputable def siteEscapeScore {ι σ : Type*} [DecidableEq ι] (muts : σ → Finset ι)
    (E : ι → ℝ) (m : σ) : ℝ :=
  ∑ i ∈ muts m, E i

/-- **Noise filter on a residue.** For site escape scores `A` on a finite type of residues, the
residue `m` satisfies

  `IsRetainedSite A m ↔ 1 / 100 ≤ A m ∧ 3 * Multiset.midpointMedian (univ.val.map A) ≤ A m`,

where the median of all residues is `Multiset.midpointMedian`, the average of the two middle
values of the sorted sample.

Source: introduced here, for the noise filter of Y. Cao, J. Wang, F. Jian, et al., Nature 602
(2022), 657–663 (Methods, "Processing of deep mutational scanning data"), where "a site was
retained for further analysis only if its total escape score was at least 0.01, and at least 3
times greater than the median score of all sites", of one antibody. -/
noncomputable def IsRetainedSite {σ : Type*} [Fintype σ] (A : σ → ℝ) (m : σ) : Prop :=
  1 / 100 ≤ A m ∧ 3 * Multiset.midpointMedian (univ.val.map A) ≤ A m

/-- **The escape score lies in `[0, 1]`.** For all real `F`, `nab`, `Nab`, `nref` and `Nref`,

  `0 ≤ escapeScore F nab Nab nref Nref ≤ 1`.

Source: derived here, from the truncation in the escape score of Y. Cao, J. Wang, F. Jian, et
al., Nature 602 (2022), 657–663 (Methods, "Processing of deep mutational scanning data"). -/
theorem escapeScore_mem_Icc (F nab Nab nref Nref : ℝ) :
    0 ≤ escapeScore F nab Nab nref Nref ∧ escapeScore F nab Nab nref Nref ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- **The three cases of the escape score.** Write `s = F * rawEscapeRatio nab Nab nref Nref`
for the scaled raw ratio. Then

* `escapeScore F nab Nab nref Nref = s` when `0 ≤ s ≤ 1`;
* `escapeScore F nab Nab nref Nref = 0` when `s ≤ 0`;
* `escapeScore F nab Nab nref Nref = 1` when `1 ≤ s`.

Source: derived here, from the truncation in the escape score of Y. Cao, J. Wang, F. Jian, et
al., Nature 602 (2022), 657–663 (Methods, "Processing of deep mutational scanning data"). -/
theorem escapeScore_cases (F nab Nab nref Nref : ℝ) :
    (0 ≤ F * rawEscapeRatio nab Nab nref Nref → F * rawEscapeRatio nab Nab nref Nref ≤ 1 →
      escapeScore F nab Nab nref Nref = F * rawEscapeRatio nab Nab nref Nref) ∧
    (F * rawEscapeRatio nab Nab nref Nref ≤ 0 → escapeScore F nab Nab nref Nref = 0) ∧
    (1 ≤ F * rawEscapeRatio nab Nab nref Nref → escapeScore F nab Nab nref Nref = 1) := by
  refine ⟨fun h0 h1 => ?_, fun h0 => ?_, fun h1 => ?_⟩
  · rw [escapeScore, max_eq_right h0, min_eq_right h1]
  · rw [escapeScore, max_eq_left h0, min_eq_right zero_le_one]
  · rw [escapeScore, max_eq_right (le_trans zero_le_one h1), min_eq_left h1]

end Domains.Biology.Immunology.AntibodyEscapeScore
