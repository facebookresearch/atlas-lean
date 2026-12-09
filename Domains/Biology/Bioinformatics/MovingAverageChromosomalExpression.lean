/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.ChromosomalMovingAverage
public import MathlibExt.Probability.Statistics.Resampling.RefittedCorrelation

/-!
# From single-cell chromosomal expression to relative copy-number evidence

We use `chromosomalExpressionProfile` without redefining the profile. Its finite normal panel
supplies each gene's mean and population standard deviation on the same scale as the query cell.
Only genes with positive reference variance enter the chromosome and start-coordinate order.
At rank `t`, a full window averages `w` standardized values starting at `t - (w - 1) / 2` on
that chromosome. The average is centered over all valid centers of the cell. Thus width 150
has 74 genes before the center and 75 after it; a chromosome end never borrows a neighbor.
The imported `movingAverage_segment` and `sampleVar_movingAverage` give the overlap fraction
for a focal shift and the variance `1 / w` for uncorrelated unit-variance scores, respectively.

A signed run describes a *candidate* gain or loss, not a DNA measurement. For comparison with
exome measurements, physical bins are distinct from the smoothing windows: the former use
base-pair coordinates, not gene counts. We give equal weight to cells, to observations within
each assay's bin, and finally to bins measured by both assays.

Source: W. Chung, H. H. Eum, H. O. Lee et al., “Single-cell RNA-seq enables comprehensive
tumour and immune cell profiling in primary breast cancer”, Nature Communications 8, 15081
(2017), Methods, “Copy number inference from RNA-seq data” and “Correlations between genomic
CNVs and inferred CNVs”. The study used 150 genes and 10 Mb bins. The finite-panel conventions,
endpoint convention and explicit treatment of unmatched or constant data are modeling choices.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.Bioinformatics.MovingAverageChromosomalExpression

open Domains.Biology.Omics.ChromosomalMovingAverage
open MathlibExt.Probability.FiniteProbability
open MathlibExt.Probability.Statistics.RefittedCorrelation
open Finset

variable {C G R E I : Type*} {length : C → ℕ} {w : ℕ}

/-- For a cell `y`, a finite normal panel `ref` and a genomic order of its positive-variance
 genes on finitely many chromosomes, the difference of the centered profiles at any two full
 width-`w` positions equals the difference of the two window sums of reference z-scores divided
 by `w`. Each sum uses the `w` consecutive ranks starting `⌊(w−1)/2⌋` before its own center;
 the two positions need not be on the same chromosome. Derived here from the smoothing and
 centering in Chung et al. (2017), Methods, “Copy number inference from RNA-seq data”. -/
theorem profile_sub_profile [Fintype C] [Fintype R] (ref : G → R → ℝ) (y : G → ℝ)
    (genome : GenomicOrder ref length) (p q : ProfilePosition length w) :
    chromosomalExpressionProfile ref y genome p - chromosomalExpressionProfile ref y genome q =
      ((∑ j : Fin w, zScore ref y (genome.order ⟨p.1, windowIndex p.2.property j⟩)) -
       (∑ j : Fin w, zScore ref y (genome.order ⟨q.1, windowIndex q.2.property j⟩))) / w := by
  simp only [chromosomalExpressionProfile, centeredProfile, recenter, movingAverage_eq_sum_div]
  ring

/-- For a finite normal panel and finitely many chromosomes, keep the panel and the genomic
 order of its positive-variance genes fixed. In one cell add `b` times each gene's own reference
 standard deviation (population divisor) to its expression, for any real `b`. At every full
 width-`w` position the centered chromosomal profile is unchanged. Derived here from Chung et
 al. (2017), Methods, “Copy number inference from RNA-seq data”; the common shift is in
 *standardized* units, not necessarily in raw expression units. -/
theorem profile_add_referenceSD [Fintype C] [Fintype R] (ref : G → R → ℝ) (y : G → ℝ)
    (genome : GenomicOrder ref length) (b : ℝ) (p : ProfilePosition length w) :
    chromosomalExpressionProfile ref (fun g ↦ y g + b * √(sampleVar (ref g))) genome p =
      chromosomalExpressionProfile ref y genome p := by
  have shift (g : RetainedGene ref) :
      zScore ref (fun k ↦ y k + b * √(sampleVar (ref k))) g = zScore ref y g + b := by
    have hs := (Real.sqrt_pos.2 g.property).ne'
    unfold zScore
    field_simp [hs]
    ring
  simp only [chromosomalExpressionProfile, shift]
  exact centeredProfile_add_const _ b p

/-- In a supplied single-cell chromosomal score profile, the inclusive interval from `a` to `b`
 on chromosome `c` is a candidate gain (`gain = true`) or loss (`gain = false`) if the full
 width-`w` centers satisfy `a ≤ b` and the score at every such center between them is strictly
 positive or strictly negative, respectively. Equal endpoints are allowed; a zero score breaks
 either run. Chung et al. (2017), Fig. 2b, interpret patterns as possible amplifications or
 deletions; this sign predicate is a formal convention, not a diagnostic cutoff from the study. -/
def IsCandidateRun (score : ProfilePosition length w → ℝ) (c : C)
    (a b : {t : Fin (length c) // FullWindow (length c) w t.val}) (gain : Bool) : Prop :=
  a ≤ b ∧ ∀ t, a ≤ t → t ≤ b → if gain then 0 < score ⟨c, t⟩ else score ⟨c, t⟩ < 0

variable [Fintype C] [DecidableEq C] [Fintype E]

/-- On finitely many chromosomes with decidable equality, match valid width-`w` single-cell
 profile centers (with supplied zero-based starts) to finitely many located exome observations.
 For positive physical width `bp`, retain exactly the keys `(chromosome, coordinate / bp)`
 occurring in both assays; division is natural-number floor division. Chung et al. (2017),
 Methods, “Correlations between genomic CNVs and inferred CNVs”, use 10 Mb bins. The half-open,
 chromosome-local grid and exclusion of unpaired bins are the conventions used here. -/
def sharedCopyNumberBins (bp : ℕ+) (start : ProfilePosition length w → ℕ)
    (locus : E → C × ℕ) : Finset (C × ℕ) :=
  (univ.image fun p ↦ (p.1, start p / bp.val)) ∩
    (univ.image fun e ↦ ((locus e).1, (locus e).2 / bp.val))

/-- At a bin represented in both the width-`w` chromosomal expression profile and the finite
 exome data, return the arithmetic means of the supplied profile scores and exome values,
 respectively. Each mean divides by its *own* number of observations at the matching chromosome
 and floor-divided zero-based coordinate, with positive bin width `bp` and finitely many
 chromosomes with decidable equality. This is the equal-observation point-data convention here
 for the binned comparison of Chung et al. (2017), Methods, “Correlations between genomic CNVs
 and inferred CNVs”. -/
noncomputable def copyNumberBinMeans (bp : ℕ+) (start : ProfilePosition length w → ℕ)
    (locus : E → C × ℕ) (score : ProfilePosition length w → ℝ) (dna : E → ℝ)
    (b : ↥(sharedCopyNumberBins bp start locus)) : ℝ × ℝ :=
  ((univ.filter fun p ↦ (p.1, start p / bp.val) = b.val).expect score,
   (univ.filter fun e ↦ ((locus e).1, (locus e).2 / bp.val) = b.val).expect dna)

/-- For a nonempty finite set of cells on the same scale as a finite normal panel, take each
 cell's centered, within-chromosome width-`w` profile in the given order of retained genes.
 Average across cells at each valid center. Using gene starts and the finite exome observations'
 supplied coordinates, average each assay within physical bins of positive width `bp` on each
 of the finitely many chromosomes (with decidable equality). Return the signed Pearson
 correlation across equally weighted shared bins, or `none` if either vector has no variation
 (including fewer than two bins). Chung et al. (2017), Methods, “Correlations between genomic
 CNVs and inferred CNVs”, describe cell averaging and Pearson correlation in 10 Mb bins; here
 coordinates are zero-based, observations are equally weighted points, and unpaired bins drop. -/
noncomputable def exomeAgreement? [Fintype R] [Fintype I] [Nonempty I] (ref : G → R → ℝ)
    (genome : GenomicOrder ref length) (y : I → G → ℝ) (w : ℕ) (bp : ℕ+)
    (locus : E → C × ℕ) (dna : E → ℝ) : Option ℝ :=
  let start (p : ProfilePosition length w) := genome.start (genome.order ⟨p.1, p.2.val⟩).val
  let score (p : ProfilePosition length w) := univ.expect fun i ↦
    chromosomalExpressionProfile ref (y i) genome p
  let means := copyNumberBinMeans bp start locus score dna
  signedPearson? (fun b ↦ (means b).1) (fun b ↦ (means b).2)

end Domains.Biology.Bioinformatics.MovingAverageChromosomalExpression
