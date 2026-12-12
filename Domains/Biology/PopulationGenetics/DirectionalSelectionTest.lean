/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.LogitLinearMixedModel
public import Domains.Biology.StatisticalGenetics.Eigenstrat
public import MathlibExt.Probability.Statistics.GeneralizedLeastSquaresBridge
public import MathlibExt.Probability.FiniteProbability
public import Mathlib.Data.Finset.Sort

/-!
# Testing a time trend at a single variant

`Transect.directionalSelectionTest` assembles the single-variant test of Akbari et al.
The same clustered diploid sample supplies the observed counts, dates, and leave-one-chromosome-out
relationship matrix. The fitted working logits and the variant-specific drift variance are inputs
from the binomial mixed-model fit, not estimates obtained from a typical variant. At those inputs
the last working generalized least-squares update gives the intercept, slope and slope variance.
Supplying an earlier iterate gives a working update, not a converged fit. We do not assert that
the numerical fitting algorithm converges or implement its stopping rule.

`gwasTailEnrichment` gives the minor-allele-frequency-adjusted enrichment used for empirical
calibration. The reported scale 1.51 is an observation from this study, not a universal correction
or the square root of its observed median inflation of 4.75. No normal null law is assumed.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped NNReal
open MathlibExt.Probability.Statistics.GeneralizedLeastSquaresBridge (glsEstimator)
open MathlibExt.Biology.StatisticalGenetics.Eigenstrat (alleleFreq)
open MathlibExt.Probability.FiniteProbability (sampleVar)

namespace Domains.Biology.PopulationGenetics.LogitLinearMixedModel

/-- A time transect records diploid allele counts `0,1,2` at the quality-controlled autosomal
markers, their chromosome labels, an assignment of individuals to nonempty clusters, and cluster
dates at or before the present, in units of twice the generation interval.

Sources: Akbari et al., *Nature* 654 (2026), Methods, “Testing for selection while correcting for
population structure”, Eq. (1), and “Covariance structure for the GLMM”, Eqs. (3)–(4). -/
structure Transect (N M C : ℕ) where
  /-- Number of copies of the counted allele in individual `i` at marker `j`.

Sources: Akbari et al., Methods, Eq. (4). -/
  genotype : Fin N → Fin M → Fin 3
  /-- Chromosome label for the leave-one-chromosome-out construction.

Sources: Akbari et al., Methods, “Covariance structure for the GLMM”, after Eq. (4). -/
  chromosome : Fin M → ℕ
  /-- Cluster containing each individual.

Sources: Akbari et al., Methods, Eq. (3). -/
  cluster : Fin N → Fin C
  /-- Every sampled cluster contains at least one diploid individual.

Sources: Akbari et al., Methods, “Fitting the generalized linear mixed model (GLMM)”. -/
  occupied : ∀ m, 0 < clusterSize cluster m
  /-- Sampling dates in units of twice the generation interval; the present is zero.

Sources: Akbari et al., Methods, Eq. (1). -/
  date : Fin C → Set.Iic (0 : ℝ)

namespace Transect

variable {N M C : ℕ} (d : Transect N M C)

/-- The frequency of allele `j` over the individuals: their mean diploid dosage divided by two.

Sources: Akbari et al., Methods, “Covariance structure for the GLMM”, Eq. (4). -/
noncomputable def sampleFrequency (j : Fin M) : ℝ :=
  alleleFreq (fun i k => ((d.genotype i k : ℕ) : ℝ)) j

/-- All polymorphic reference markers on chromosomes other than that of the tested marker `j`.

Sources: Akbari et al., Methods, “Covariance structure for the GLMM”, following Eq. (4). -/
noncomputable def referenceMarkers (j : Fin M) : Finset (Fin M) :=
  Finset.univ.filter fun k => d.chromosome k ≠ d.chromosome j ∧
    0 < d.sampleFrequency k ∧ d.sampleFrequency k < 1

/-- The cluster relationship matrix for testing `j`: average the individual GRM over cluster
pairs, computing its standardized genotype products only at `referenceMarkers j`. An empty
panel gives the zero matrix by the underlying GRM convention; the test rejects such input.

Sources: Akbari et al., Methods, “Covariance structure for the GLMM”, Eqs. (3)–(4). -/
noncomputable def locoRelationship (j : Fin M) : Matrix (Fin C) (Fin C) ℝ :=
  let e := (d.referenceMarkers j).orderEmbOfFin rfl
  clusterRelationship d.cluster (genotypeRelationship
    (fun i k => ((d.genotype i (e k) : ℕ) : ℝ)) (fun k => d.sampleFrequency (e k)))

/-- The leave-one-chromosome-out cluster matrix is positive semidefinite, including for an
empty reference panel. Each retained frequency lies strictly between zero and one.

Sources: Derived here from Akbari et al., Methods, Eqs. (3)–(4). -/
theorem locoRelationship_posSemidef (j : Fin M) : (d.locoRelationship j).PosSemidef := by
  apply posSemidef_clusterRelationship
  apply posSemidef_genotypeRelationship
  intro k
  have h := (d.referenceMarkers j).orderEmbOfFin_mem rfl k
  have hf := (Finset.mem_filter.mp h).2.2
  exact ⟨hf.1.le, hf.2.le⟩

/-- The observed allele count at `j` in cluster `m`, summed over its diploid individuals.

Sources: Akbari et al., Methods, “Fitting the generalized linear mixed model (GLMM)”. -/
def observedCount (j : Fin M) (m : Fin C) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => d.cluster i = m), (d.genotype i j : ℕ)

/-- Binomial working weight `2 nₘ pₘ(1−pₘ)` with `pₘ = sigmoid(ηₘ)` at the working logits.

Sources: Sun et al., *Bioinformatics* 35 (2019), §2 (binomial PQL pseudo-data); Akbari et al.,
Methods, “Fitting the generalized linear mixed model (GLMM)”. -/
noncomputable def workingWeight (η : Fin C → ℝ) (m : Fin C) : ℝ :=
  2 * (clusterSize d.cluster m : ℝ) * Real.sigmoid (η m) * (1 - Real.sigmoid (η m))

/-- Nonempty clusters and finite working logits give strictly positive binomial working weights.

Sources: Derived here from the binomial model in Akbari et al., Methods, Eq. (1). -/
theorem workingWeight_pos (η : Fin C → ℝ) (m : Fin C) : 0 < d.workingWeight η m := by
  have hn : 0 < (clusterSize d.cluster m : ℝ) := by exact_mod_cast d.occupied m
  exact mul_pos (mul_pos (mul_pos zero_lt_two hn) (Real.sigmoid_pos _))
    (sub_pos.mpr (Real.sigmoid_lt_one _))

/-- Working response `ηₘ + (Yₘ − 2 nₘ pₘ)/wₘ`: the observed binomial residual divided by the
logit derivative of its mean. The observed counts are those of the tested variant.

Sources: Sun et al., *Bioinformatics* 35 (2019), §2 (PQL pseudo-data); Akbari et al.,
Supplementary Information §8 (binomial PQLseqPy fit). -/
noncomputable def workingResponse (j : Fin M) (η : Fin C → ℝ) (m : Fin C) : ℝ :=
  η m + (d.observedCount j m - 2 * (clusterSize d.cluster m : ℝ) * Real.sigmoid (η m)) /
    d.workingWeight η m

/-- The working covariance `V = diag(1/wₘ) + σ² K` for the variant, with nonnegative drift
variance and the leave-one-chromosome-out cluster relationship matrix.

Sources: Akbari et al., Methods, Eq. (1) and Supplementary Information §8; Sun et al.,
*Bioinformatics* 35 (2019), §2 (working linear mixed model). -/
noncomputable def workingCovariance (j : Fin M) (η : Fin C → ℝ) (drift : ℝ≥0) :
    Matrix (Fin C) (Fin C) ℝ :=
  diagonal (fun m => (d.workingWeight η m)⁻¹) + (drift : ℝ) • d.locoRelationship j

/-- `V` is positive definite even when the relationship matrix is singular or drift is zero.

Sources: Derived here from Akbari et al., Methods, Eqs. (1), (3)–(4), and the PQL weights. -/
theorem workingCovariance_posDef (j : Fin M) (η : Fin C → ℝ) (drift : ℝ≥0) :
    (d.workingCovariance j η drift).PosDef :=
  (posDef_diagonal_iff.mpr fun m => inv_pos.mpr (d.workingWeight_pos η m)).add_posSemidef
    ((d.locoRelationship_posSemidef j).smul drift.property)

/-- The two columns of the fixed-effect design: the intercept followed by sampling date.

Sources: Akbari et al., Methods, “Testing for selection while correcting for population
structure”, Eq. (1). -/
noncomputable def timeDesign : Matrix (Fin C) (Fin 2) ℝ :=
  fun m => ![1, (d.date m : ℝ)]

/-- For two distinct dates, the intercept and slope are identifiable in the working regression:
the inverse information `(Xᵀ V⁻¹ X)⁻¹` has a strictly positive slope diagonal.

Sources: Derived here from the design in Akbari et al., Methods, Eq. (1), and GLS covariance. -/
theorem slopeVariance_pos {m n : Fin C} (ht : d.date m ≠ d.date n) (j : Fin M)
    (η : Fin C → ℝ) (drift : ℝ≥0) :
    0 < (d.timeDesignᵀ * (d.workingCovariance j η drift)⁻¹ * d.timeDesign)⁻¹ 1 1 := by
  have hinj : Function.Injective d.timeDesign.mulVec := by
    intro a b h
    have he (i : Fin C) : a 0 + (d.date i : ℝ) * a 1 = b 0 + (d.date i : ℝ) * b 1 := by
      simpa [timeDesign, mulVec, dotProduct, Fin.sum_univ_two] using congrFun h i
    have hd : (d.date m : ℝ) - d.date n ≠ 0 := sub_ne_zero.mpr fun e => ht (Subtype.ext e)
    have hprod : ((d.date m : ℝ) - d.date n) * (a 1 - b 1) = 0 := by
      linear_combination he m - he n
    have hs := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hd)
    funext k
    fin_cases k
    · simpa [hs] using he m
    · exact hs
  have hpd := (d.workingCovariance_posDef j η drift).inv.conjTranspose_mul_mul_same hinj
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hpd
  exact hpd.inv.diag_pos

end Transect

/-- The outputs of one successful single-variant test: the fitted joint law of random effects
and counts, the logit variance share of the time trend, and the signed nominal statistic `Z`.

Sources: Akbari et al., Methods, Eqs. (1)–(4), and “Test of selection on single variants”. -/
structure VariantTest (C : ℕ) where
  /-- Joint law of random effects and cluster counts at the fitted parameters.

Sources: Akbari et al., Methods, Eq. (1) and the cluster-count model. -/
  law : Measure (EuclideanSpace ℝ (Fin C) × (Fin C → ℕ))
  /-- Fraction of fitted logit variance due to the date trend.

Sources: Akbari et al., Methods, Eq. (2). -/
  trendShare : ℝ
  /-- Fitted slope in units of its strictly positive working standard error.

Sources: Akbari et al., “Test of selection on single variants”. -/
  z : ℝ

/-- The single-variant logit mixed-model test given the final working logits and the drift
refitted at this variant. Using the two-column date design `X`, working response `u` and
covariance `V`, let `(α̂,ŝ) = (XᵀV⁻¹X)⁻¹XᵀV⁻¹u` and `SE² = [(XᵀV⁻¹X)⁻¹]₁₁` (zero-based).
Return the model law, `ŝ² Var(t)/(ŝ² Var(t)+σ²)` over individual dates, and `Z = ŝ/SE` for the
two-sided alternative to `s = 0`. Return `none` at a monomorphic tested marker, with no usable
reference markers, below the genome-wide drift floor for this minor allele frequency, or without
a positive slope variance. The variance-share convention at `0/0` is zero.

Sources: Akbari et al., *Nature* 654 (2026), Methods, Eqs. (1)–(4), “Test of selection on
single variants”, and Supplementary Information §8; Sun et al., *Bioinformatics* 35 (2019), §2. -/
noncomputable def Transect.directionalSelectionTest {N M C : ℕ} (d : Transect N M C)
    (j : Fin M) (η : Fin C → ℝ) (drift : ℝ≥0) (floor : ℝ → ℝ≥0) : Option (VariantTest C) :=
  let f := d.sampleFrequency j
  let X := d.timeDesign
  let V := d.workingCovariance j η drift
  let b := glsEstimator X V (d.workingResponse j η)
  let v := (Xᵀ * V⁻¹ * X)⁻¹ 1 1
  if 0 < min f (1 - f) ∧ (d.referenceMarkers j).Nonempty ∧ floor (min f (1 - f)) ≤ drift ∧
      0 < v then
    some { law := mixedModelLaw (clusterSize d.cluster) (fun m => d.date m) (d.locoRelationship j)
             (b 0) (b 1) drift
           trendShare := varianceShare (b 1) (sampleVar fun i => (d.date (d.cluster i) : ℝ)) drift
           z := b 1 / √v }
  else none

/-- At two distinct dates the test is defined exactly when the tested marker is polymorphic,
the reference panel is nonempty, and the fitted drift meets the floor at this marker's MAF.
In particular a fit exactly at the floor is allowed.

Sources: Derived here from Akbari et al., Methods, “Testing for selection while correcting for
population structure” and “Covariance structure for the GLMM”. -/
theorem Transect.test_isSome_iff {N M C : ℕ} (d : Transect N M C) {m n : Fin C}
    (ht : d.date m ≠ d.date n) (j : Fin M) (η : Fin C → ℝ) (drift : ℝ≥0) (floor : ℝ → ℝ≥0) :
    (d.directionalSelectionTest j η drift floor).isSome ↔
      0 < min (d.sampleFrequency j) (1 - d.sampleFrequency j) ∧ (d.referenceMarkers j).Nonempty ∧
        floor (min (d.sampleFrequency j) (1 - d.sampleFrequency j)) ≤ drift := by
  simp [directionalSelectionTest, d.slopeVariance_pos ht j η drift, apply_ite]

/-- Every reported joint law is a probability measure, not just a formal covariance and a
collection of marginal frequency parameters.

Sources: Derived here from Akbari et al., Methods, Eq. (1) and the binomial cluster model. -/
theorem Transect.test_isProbabilityMeasure {N M C : ℕ} (d : Transect N M C) (j : Fin M)
    (η : Fin C → ℝ) (drift : ℝ≥0) (floor : ℝ → ℝ≥0) {r : VariantTest C}
    (h : d.directionalSelectionTest j η drift floor = some r) : IsProbabilityMeasure r.law := by
  unfold directionalSelectionTest at h
  dsimp only at h
  split at h
  · cases h
    exact isProbabilityMeasure_mixedModelLaw
  · contradiction

/-- For a successful fit, the nominal statistic vanishes exactly when the *estimated* slope
vanishes. A zero true slope does not force that event in noisy data.

Sources: Derived here from Akbari et al., “Test of selection on single variants”. -/
theorem Transect.test_z_eq_zero_iff {N M C : ℕ} (d : Transect N M C) (j : Fin M)
    (η : Fin C → ℝ) (drift : ℝ≥0) (floor : ℝ → ℝ≥0) {r : VariantTest C}
    (h : d.directionalSelectionTest j η drift floor = some r) :
    r.z = 0 ↔ glsEstimator d.timeDesign (d.workingCovariance j η drift) (d.workingResponse j η) 1
      = 0 := by
  unfold directionalSelectionTest at h
  dsimp only at h
  split at h
  · rename_i hv
    cases h
    simp [div_eq_zero_iff, (Real.sqrt_pos.mpr hv.2.2.2).ne']
  · contradiction

/-- The reported empirical significance rule for this transect: `|X| > 5.45` with
`X = Z/1.51`. Both numbers are the published rounded calibration, not a normal-tail test.

Sources: Akbari et al., “Test of selection on single variants”, Fig. 1a and Supplementary
Information §3, “Statistical criterion for genome-wide significance”. -/
def VariantTest.significant {C : ℕ} (r : VariantTest C) : Prop := 5.45 < |r.z / 1.51|

/-- Using the reported rounded scale and strict cutoff, selection is called in either direction
exactly when `|Z| > 8.2295`. In particular equality at the cutoff is not a call.

Sources: Derived here from Akbari et al., “Test of selection on single variants”, Fig. 1a. -/
theorem VariantTest.significant_iff {C : ℕ} (r : VariantTest C) :
    r.significant ↔ 8.2295 < |r.z| := by
  rw [VariantTest.significant, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1.51),
    lt_div_iff₀ (by norm_num)]
  norm_num

/-- Empirical GWAS enrichment among the markers in a pruned panel with `|Zᵢ| ≥ c`. In any set
`S`, `R(S)` is the mean of `yᵢ/sigmoid(a+b fᵢ)`, where `yᵢ` is the independent GWAS-hit indicator
and `fᵢ` the minor allele frequency. Return `R(tail)/R(panel)`, or `none` when the tail is empty
or the panel has zero baseline. Indexing by absolute score orders the same tails as two-sided
nominal significance. The fitted MAF regression coefficients are inputs.

Sources: Akbari et al., Supplementary Information §3, “Statistical criterion for genome-wide
significance”, definitions of `R(t)` and `E(t)`; main text Fig. 1a. -/
noncomputable def gwasTailEnrichment {ι : Type*} (panel : Finset ι) (z maf : ι → ℝ)
    (hit : ι → Bool) (a b cutoff : ℝ) : Option ℝ :=
  let rate (s : Finset ι) := (∑ i ∈ s, if hit i then (Real.sigmoid (a + b * maf i))⁻¹ else 0) /
    (s.card : ℝ)
  let tail := panel.filter fun i => cutoff ≤ |z i|
  if tail.Nonempty ∧ 0 < rate panel then some (rate tail / rate panel) else none

end Domains.Biology.PopulationGenetics.LogitLinearMixedModel
