/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.SingleSampleEnrichment
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace Domains.Biology.CancerGenomics.EstimatePurity

open Domains.Biology.Omics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The published ESTIMATE cosine calibration predicts the fraction of malignant cells in one
bulk tumour specimen. The genes `ι` of the specimen are ranked by decreasing expression, `r i`
being the rank of gene `i`, and `stromal` and `immune` are two gene signatures. The stromal and
immune scores are the single-sample enrichment scores `enrichmentScore r stromal` and
`enrichmentScore r immune`, and the ESTIMATE score is their sum (the source says that the two
scores are combined as the ESTIMATE score; it does not state the combination rule). The
estimate is
`cos (0.6049872018 + 0.0001467884 * (enrichmentScore r stromal + enrichmentScore r immune))`,
with the angle in radians and both printed coefficients taken as exact decimals.

The published calibration uses the 141-gene stromal and immune signatures, scored with the
study's 10,412 common genes as background, and its coefficients were fitted on TCGA Affymetrix
data. This is a fitted rule, not an identity for the true fraction in `[0, 1]`. The definition
takes any rank vector and any two gene sets, with the conventions of `enrichmentScore`
(`x / 0 = 0`), and does not clip its value to `[0, 1]`.

Source: K. Yoshihara et al., “Inferring tumour purity and stromal and immune cell admixture
from expression data”, *Nature Communications* 4 (2013), 2612,
<https://doi.org/10.1038/ncomms3612>, Methods, “ESTIMATE” (the stromal and immune scores by
single-sample enrichment of the two signatures, combined as the ESTIMATE score, and
equation (1)); “Gene selection” for the signatures; and “Mutation analysis” for the scoring
background. -/
noncomputable def predictedTumourPurity (r : ι → ℕ) (stromal immune : Finset ι) : ℝ :=
  Real.cos (0.6049872018 + 0.0001467884 *
    (SingleSampleEnrichment.enrichmentScore r stromal +
      SingleSampleEnrichment.enrichmentScore r immune))

end Domains.Biology.CancerGenomics.EstimatePurity
