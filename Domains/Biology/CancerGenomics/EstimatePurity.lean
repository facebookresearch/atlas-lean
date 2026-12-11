/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace Domains.Biology.CancerGenomics.EstimatePurity

/-- The published ESTIMATE cosine calibration predicts the fraction of malignant cells in
one bulk tumour specimen. The input `estimateScore` is the reported sum of the stromal and
immune single-sample enrichment scores for that specimen, on the Affymetrix calibration
scale. The two signatures each have 141 genes; their scoring background is the study's
10,412 common genes. This function takes the sum as input; it does not rank genes or
compute the enrichment scores.

The estimate is `cos (0.6049872018 + 0.0001467884 * estimateScore)`, with the angle in
radians and both printed coefficients taken as exact decimals. This is a fitted rule,
not an identity for the true fraction in `[0, 1]`. The formula takes any real input, with
no clipping or guarantee about a score off the calibration scale.

Source: K. Yoshihara et al., “Inferring tumour purity and stromal and immune cell admixture
from expression data”, *Nature Communications* 4 (2013), 2612,
<https://doi.org/10.1038/ncomms3612>, Methods, “ESTIMATE”, equation (1), “Gene selection”
for the signatures, and “Mutation analysis” for the scoring background. -/
noncomputable def predictedTumourPurity (estimateScore : ℝ) : ℝ :=
  Real.cos (0.6049872018 + 0.0001467884 * estimateScore)

end Domains.Biology.CancerGenomics.EstimatePurity
