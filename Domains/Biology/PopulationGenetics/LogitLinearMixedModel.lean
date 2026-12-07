/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Domains.Biology.StatisticalGenetics.GREML
public import Domains.Biology.StatisticalGenetics.Relatedness
public import Domains.Biology.PopulationGenetics.Classical.HaploidSelection
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Logit-linear mixed model for directional selection in a time transect

Akbari et al. (Nature 2026) test single variants `j` for directional selection in ancient DNA
with a generalized linear mixed model. Clusters `m` of individuals of similar ancestry and date,
sampled at dates `t_m`, carry allele counts `Y_m ~ Bin(2 n_m, p_m)` for `n_m` diploid
individuals, and the log-odds of the frequency follow

  `ln (p_m / (1 - p_m)) = α + s t_m + g_m`,  `g ~ N(0, σ² K)`  (Eq. 1),

with intercept `α`, selection coefficient `s` and drift variance `σ²` (the index `j` is dropped).
The covariance `K` is the cluster-level genetic relationship matrix
`K_mn = (1 / (N_m N_n)) ∑_{i ∈ c_m} ∑_{i' ∈ c_n} A_{ii'}` (Eq. 3) built from the genetic
relationship matrix `A_{ii'} = (1/M) ∑_k (G_ik - 2 f_k)(G_i'k - 2 f_k) / (2 f_k (1 - f_k))`
of the individuals (Eq. 4). Directional selection at the variant is the alternative `s ≠ 0`, and
the share of logit-scale variance attributed to the trend is
`s² Var(t) / (s² Var(t) + σ²)` (Eq. 2).

This file states the model and Eqs. (2)–(4). `genotypeRelationship` is Eq. (4),
`clusterRelationship` is Eq. (3), and `varianceShare` is Eq. (2). The model itself is the joint
law `mixedModelLaw` of the random effect and the counts: the random effect has law
`randomEffectLaw` (`N(0, σ² K)`), and given it the counts have the law `countLaw` of independent
binomial counts with frequencies `frequency`.

## Main results

* `genotypeRelationship_eq_grm`, `posSemidef_genotypeRelationship`: for frequencies in `[0, 1]`,
  Eq. (4) is the GREML matrix `X Xᵀ / M` of the standardized genotypes, hence positive
  semidefinite; `genotypeRelationship_ibd`, `integral_genotypeRelationship_ibd`: under Malécot
  IBD models at the `M` SNPs, with their frequencies in place of `f_k`, Eq. (4) averages the
  one-locus GRM entries and, under a probability measure, has mean twice the average kinship.
* `posSemidef_clusterRelationship`: Eq. (3) is positive semidefinite when `A` is;
  `clusterRelationship_apply_of_injective`: with one individual per cluster it is `A`.
* `log_frequency_div`: the logit link; `frequency_eq_frequency_iff`: two clusters with
  different dates and equal random effects have equal frequencies exactly when `s = 0`.
* `mixedModelLaw_prod`, `fst_mixedModelLaw`, `snd_mixedModelLaw_apply`: the joint law of the
  random effect and the counts, the law `N(0, σ² K)` of the random effect, and the binomial
  mixture law of the counts; `integral_log_frequency_div`: the log-odds of `p_m` have mean
  `α + s t_m`; `covariance_mixedModelLaw`, `variance_log_frequency_div`: for `K` positive
  semidefinite and `σ² ≥ 0`, the random effects have covariance `σ² K` and the log-odds of `p_m`
  have variance `σ² K_mm`; `mixedModelLaw_slope_zero`: with `s = 0` the model does not depend
  on the dates.
* `iterate_select_true_eq_sigmoid`: haploid selection on two types with constant positive
  fitnesses `w_0`, `w_1` and positive initial frequencies gives the frequency trajectory
  `σ(α + s k)` of the fixed effect, with `s = ln (w_1 / w_0)`.
* `varianceShare_nonneg`, `varianceShare_lt_one`, `varianceShare_eq_zero_iff`: for `v ≥ 0` and
  `σ² > 0`, Eq. (2) lies in `[0, 1)`, and for `v > 0` and `σ² ≥ 0` it vanishes exactly when
  `s = 0`; `variance_linear_add`, `varianceShare_variance`: for independent square-integrable
  `T` and `G` under a probability measure, Eq. (2) is `Var(s T) / Var(α + s T + G)`.

## Implementation notes

* Dates are arbitrary reals. The source measures them backwards from the present, so `t_m ≤ 0`,
  in units of twice the generation interval; no statement here needs either convention.
* `genotypeRelationship` takes the SNP set and the frequencies `f_k` as inputs, so any choice of
  SNPs, such as the source's leave-one-chromosome-out sets, is covered.
* Not stated: the penalized quasi-likelihood fit of `α`, `s` and `σ²`, the standard error of
  `ŝ` and the statistic `Z = ŝ / SE(ŝ)`, the lower bound on `σ²` by the genome-wide value for
  the minor allele frequency, and the empirical calibration of `Z` against genome-wide
  association signals.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace Domains.Biology.PopulationGenetics.LogitLinearMixedModel

/-! ### Genetic relationship matrices -/

section Relationship

variable {N M : ℕ}

/-- **Standardized genotype matrix.** For genotypes `G_ik` of `N` individuals at `M` SNPs and
allele frequencies `f_k`, `X_ik = (G_ik - 2 f_k) / √(2 f_k (1 - f_k))`. When
`2 f_k (1 - f_k) ≤ 0` the square root is `0` and the column is `0` (`x / 0 = 0`).

Source: J. Yang, B. Benyamin, B. P. McEvoy et al., "Common SNPs explain a large proportion of
the heritability for human height", Nat. Genet. 42 (2010), 565–569 (standardized genotypes of
the GRM). -/
noncomputable def standardizedGenotype (G : Matrix (Fin N) (Fin M) ℝ) (f : Fin M → ℝ) :
    Matrix (Fin N) (Fin M) ℝ :=
  fun i k => (G i k - 2 * f k) / √(2 * f k * (1 - f k))

/-- **Genetic relationship matrix of a time transect.** For genotypes `G_ik` of `N` individuals
at `M` SNPs and allele frequencies `f_k`,
`A_{ii'} = (1/M) ∑_k (G_ik - 2 f_k)(G_i'k - 2 f_k) / (2 f_k (1 - f_k))`. A SNP with
`f_k ∈ {0, 1}` contributes `0` (`x / 0 = 0`), and `A = 0` when `M = 0`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, "Covariance structure for the GLMM",
Eq. (4). -/
noncomputable def genotypeRelationship (G : Matrix (Fin N) (Fin M) ℝ) (f : Fin M → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i i' => 1 / (M : ℝ) * ∑ k, (G i k - 2 * f k) * (G i' k - 2 * f k) / (2 * f k * (1 - f k))

/-- **Eq. (4) is the GREML matrix of standardized genotypes.** For allele frequencies in
`[0, 1]`, every entry of `genotypeRelationship G f` is the entry of the GREML genetic
relationship matrix `X Xᵀ / M` of the standardized genotypes `X = standardizedGenotype G f`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (4); J. Yang, B. Benyamin,
B. P. McEvoy et al., Nat. Genet. 42 (2010), 565–569. -/
theorem genotypeRelationship_eq_grm (G : Matrix (Fin N) (Fin M) ℝ) {f : Fin M → ℝ}
    (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1) (i i' : Fin N) :
    genotypeRelationship G f i i' =
      MathlibExt.Biology.StatisticalGenetics.GREML.grm (standardizedGenotype G f) i i' := by
  simp only [genotypeRelationship, MathlibExt.Biology.StatisticalGenetics.GREML.grm,
    standardizedGenotype]
  rw [one_div_mul_eq_div]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : 0 ≤ 2 * f k * (1 - f k) := by
    have := hf k
    exact mul_nonneg (mul_nonneg zero_le_two this.1) (sub_nonneg.2 this.2)
  rw [div_mul_div_comm, Real.mul_self_sqrt hc]

/-- **The genetic relationship matrix is positive semidefinite.** For allele frequencies in
`[0, 1]`, `genotypeRelationship G f` is positive semidefinite, as `(1/M) X Xᵀ` for the
standardized genotypes `X`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (4). -/
theorem posSemidef_genotypeRelationship (G : Matrix (Fin N) (Fin M) ℝ) {f : Fin M → ℝ}
    (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1) : (genotypeRelationship G f).PosSemidef := by
  set X := standardizedGenotype G f
  have h : genotypeRelationship G f = (1 / (M : ℝ)) • (X * Xᴴ) := by
    ext i i'
    rw [genotypeRelationship_eq_grm G hf]
    simp [MathlibExt.Biology.StatisticalGenetics.GREML.grm, Matrix.mul_apply, X,
      div_eq_inv_mul]
  rw [h]
  exact (posSemidef_self_mul_conjTranspose X).smul (by positivity)

open MathlibExt.Biology.StatisticalGenetics.Relatedness in
/-- **Eq. (4) averages one-locus GRM entries.** Given Malécot IBD models `D k` at the `M` SNPs,
the genotypes of an outcome `ω` and the model frequencies `p_k` in place of `f_k` give
`A_{ii'} = (1/M) ∑_k A^{(k)}_{ii'}(ω)`, where `A^{(k)}` is the one-locus GRM entry
`IBDModel.grm` of the `k`-th model.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (4). -/
theorem genotypeRelationship_ibd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (D : Fin M → IBDModel μ (Fin N)) (ω : Ω) (i i' : Fin N) :
    genotypeRelationship (fun i k => (D k).genotype i ω) (fun k => (D k).p) i i' =
      1 / (M : ℝ) * ∑ k, (D k).grm i i' ω :=
  rfl

open MathlibExt.Biology.StatisticalGenetics.Relatedness in
private theorem integrable_grm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ι : Type*} (D : IBDModel μ ι) (i j : ι) :
    Integrable (fun ω => D.grm i j ω) μ := by
  unfold IBDModel.grm
  refine Integrable.div_const ?_ _
  have := ((D.integrable_genotype_mul i j).sub
    ((D.integrable_genotype i).mul_const (2 * D.p))).sub
    (((D.integrable_genotype j).mul_const (2 * D.p)).sub (integrable_const (4 * D.p ^ 2)))
  exact this.congr (ae_of_all _ fun ω => by simp only [Pi.sub_apply]; ring)

open MathlibExt.Biology.StatisticalGenetics.Relatedness in
/-- **Mean relationship under IBD models.** Given Malécot IBD models `D k` at the `M` SNPs under
a probability measure, the matrix of Eq. (4) built from their genotypes and frequencies has mean
`𝔼[A_{ii'}] = (1/M) ∑_k 2 φ^{(k)}_{ii'}`, twice the average over the SNPs of the kinship
coefficients `φ^{(k)}_{ii'}`.

Source: J. Yang, B. Benyamin, B. P. McEvoy et al., "Common SNPs explain a large proportion of
the heritability for human height", Nat. Genet. 42 (2010), 565–569 (unbiasedness of the GRM);
A. Akbari, A. Perry, A. R. Barton et al., Nature 654 (2026), Methods, Eq. (4). -/
theorem integral_genotypeRelationship_ibd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (D : Fin M → IBDModel μ (Fin N)) (i i' : Fin N) :
    ∫ ω, genotypeRelationship (fun i k => (D k).genotype i ω) (fun k => (D k).p) i i' ∂μ =
      1 / (M : ℝ) * ∑ k, 2 * (D k).kinship i i' := by
  simp_rw [genotypeRelationship_ibd]
  rw [integral_const_mul, integral_finsetSum _ fun k _ => integrable_grm (D k) i i']
  simp_rw [IBDModel.integral_grm]

end Relationship

section Cluster

variable {ι κ : Type*} [Fintype ι] [DecidableEq κ]

/-- **Cluster size.** For an assignment `c` of individuals to clusters, `N_m` is the number of
individuals `i` with `c i = m`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, "Covariance structure for the GLMM",
Eq. (3). -/
def clusterSize (c : ι → κ) (m : κ) : ℕ := (Finset.univ.filter fun i => c i = m).card

/-- **Cluster-level relationship matrix.** For an assignment `c` of individuals to clusters and
a relationship matrix `A` of the individuals,
`K_mn = (1 / (N_m N_n)) ∑_{i ∈ c_m} ∑_{i' ∈ c_n} A_{ii'}`, the average of `A` over the pairs of
individuals of clusters `m` and `n`. A cluster with no individuals has a zero row and column.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, "Covariance structure for the GLMM",
Eq. (3). -/
noncomputable def clusterRelationship (c : ι → κ) (A : Matrix ι ι ℝ) : Matrix κ κ ℝ :=
  fun m n => 1 / ((clusterSize c m : ℝ) * clusterSize c n) *
    ∑ i ∈ Finset.univ.filter (fun i => c i = m),
      ∑ i' ∈ Finset.univ.filter (fun i' => c i' = n), A i i'

private noncomputable def clusterAverage (c : ι → κ) : Matrix ι κ ℝ :=
  fun i m => if c i = m then 1 / (clusterSize c m : ℝ) else 0

private theorem clusterRelationship_eq_mul (c : ι → κ) (A : Matrix ι ι ℝ) :
    clusterRelationship c A = (clusterAverage c)ᵀ * A * clusterAverage c := by
  ext m n
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [clusterRelationship, clusterAverage, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : c i = m
  · simp only [hi, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : c j = n
    · simp only [hj, ↓reduceIte]
      ring
    · simp [hj]
  · simp [hi]

/-- **Cluster relationship matrices are positive semidefinite.** If `A` is positive
semidefinite, so is `clusterRelationship c A`, which is `Pᵀ A P` for `P_im = [c i = m] / N_m`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (3). -/
theorem posSemidef_clusterRelationship (c : ι → κ) {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) : (clusterRelationship c A).PosSemidef := by
  rw [clusterRelationship_eq_mul]
  simpa using hA.conjTranspose_mul_mul_same (clusterAverage c)

/-- **Singleton clusters.** When every individual has a cluster of its own (`c` injective), the
cluster relationship matrix is the individual one: `K_{c i, c i'} = A_{ii'}`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (3). -/
theorem clusterRelationship_apply_of_injective {c : ι → κ} (hc : Function.Injective c)
    (A : Matrix ι ι ℝ) (i i' : ι) : clusterRelationship c A (c i) (c i') = A i i' := by
  have h : ∀ j : ι, (Finset.univ.filter fun l => c l = c j) = {j} := by
    intro j
    ext l
    simp [hc.eq_iff]
  simp [clusterRelationship, clusterSize, h]

end Cluster

/-! ### The model -/

section Model

variable {κ : Type*}

/-- **Logit-scale linear predictor.** For clusters `m` with sampling dates `t_m`, intercept `α`,
selection coefficient `s` and random effect `g`, `η_m = α + s t_m + g_m`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, "Testing for selection while
correcting for population structure", Eq. (1). -/
def linearPredictor (α s : ℝ) (t : κ → ℝ) (g : EuclideanSpace ℝ κ) (m : κ) : ℝ :=
  α + s * t m + g m

/-- **Allele frequency of a cluster's population.** `p_m = σ(η_m) = 1 / (1 + e^{-η_m})` for the
linear predictor `η_m = α + s t_m + g_m`: the inverse of the logit link.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (1). -/
noncomputable def frequency (α s : ℝ) (t : κ → ℝ) (g : EuclideanSpace ℝ κ) (m : κ) : ℝ :=
  Real.sigmoid (linearPredictor α s t g m)

private theorem sigmoid_div_one_sub (y : ℝ) :
    Real.sigmoid y / (1 - Real.sigmoid y) = Real.exp y := by
  have h1 : 0 < 1 + Real.exp (-y) := by positivity
  rw [Real.sigmoid_def]
  rw [Real.exp_neg] at h1 ⊢
  have he : 0 < Real.exp y := Real.exp_pos y
  field_simp
  ring

/-- **Logit link.** The log-odds of the frequency are the linear predictor:
`ln (p_m / (1 - p_m)) = α + s t_m + g_m`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (1). -/
theorem log_frequency_div (α s : ℝ) (t : κ → ℝ) (g : EuclideanSpace ℝ κ) (m : κ) :
    Real.log (frequency α s t g m / (1 - frequency α s t g m)) = α + s * t m + g m := by
  rw [frequency, sigmoid_div_one_sub, Real.log_exp, linearPredictor]

/-- **Frequencies lie strictly between 0 and 1.** `0 < p_m < 1`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (1). -/
theorem frequency_mem_Ioo (α s : ℝ) (t : κ → ℝ) (g : EuclideanSpace ℝ κ) (m : κ) :
    frequency α s t g m ∈ Set.Ioo 0 1 :=
  ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- **Dates change frequencies exactly under directional selection.** For two clusters with
different dates and equal random effects, the frequencies are equal exactly when `s = 0`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (1) and the test of `s ≠ 0`. -/
theorem frequency_eq_frequency_iff {α s : ℝ} {t : κ → ℝ} {g : EuclideanSpace ℝ κ} {m m' : κ}
    (ht : t m ≠ t m') (hg : g m = g m') :
    frequency α s t g m = frequency α s t g m' ↔ s = 0 := by
  rw [frequency, frequency, Real.sigmoid_inj, linearPredictor, linearPredictor, hg]
  constructor
  · intro h
    have : s * (t m - t m') = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 h) ht
  · rintro rfl
    simp

variable [Fintype κ]

/-- **Conditional law of the allele counts.** Given the random effect `g`, the counts of the
clusters are independent, and the count of cluster `m`, made of `n_m` diploid individuals, is
`Bin(2 n_m, p_m)` with `p_m = σ(α + s t_m + g_m)`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (1) and "Fitting the
generalized linear mixed model (GLMM)" (counts `B(2 n_i, p_ij)` of clusters). -/
noncomputable def countLaw (n : κ → ℕ) (α s : ℝ) (t : κ → ℝ) (g : EuclideanSpace ℝ κ) :
    Measure (κ → ℕ) :=
  Measure.pi fun m => binomial (2 * n m) (unitInterval.sigmoid (linearPredictor α s t g m))

private theorem countLaw_singleton (n : κ → ℕ) (α s : ℝ) (t : κ → ℝ)
    (x : EuclideanSpace ℝ κ) (y : κ → ℕ) :
    countLaw n α s t x {y} =
      ∏ m, binomial (2 * n m) (unitInterval.sigmoid (linearPredictor α s t x m)) {y m} := by
  rw [countLaw, ← Set.univ_pi_singleton, Measure.pi_pi]

/-- **The conditional count law depends measurably on the random effect.** The map
`g ↦ countLaw n α s t g` is measurable.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (1). -/
theorem measurable_countLaw (n : κ → ℕ) (α s : ℝ) (t : κ → ℝ) :
    Measurable (countLaw n α s t) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have h : ∀ x, countLaw n α s t x B =
      ⨆ F : Finset (κ → ℕ), ∑ y ∈ F, B.indicator (fun y => countLaw n α s t x {y}) y := by
    intro x
    rw [← tsum_eq_iSup_sum, Measure.tsum_indicator_apply_singleton _ _ hB]
  simp_rw [h]
  refine Measurable.iSup fun F => Finset.measurable_sum _ fun y _ => ?_
  by_cases hy : y ∈ B
  · simp only [Set.indicator_of_mem hy, countLaw_singleton, binomial_singleton]
    refine Finset.measurable_prod _ fun m _ => ?_
    refine (ENNReal.continuous_ofReal.comp ?_).measurable
    have hc : Continuous fun x : EuclideanSpace ℝ κ =>
        ((unitInterval.sigmoid (linearPredictor α s t x m) : unitInterval) : ℝ) := by
      change Continuous fun x : EuclideanSpace ℝ κ => Real.sigmoid (α + s * t m + x m)
      fun_prop
    fun_prop
  · simp [hy]

/-- **Count kernel.** The conditional law `countLaw n α s t` of the counts given the random
effect, as a kernel from random effects to count vectors.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (1). -/
noncomputable def countKernel (n : κ → ℕ) (α s : ℝ) (t : κ → ℝ) :
    Kernel (EuclideanSpace ℝ κ) (κ → ℕ) where
  toFun := countLaw n α s t
  measurable' := measurable_countLaw n α s t

variable [DecidableEq κ]

/-- **Law of the random effect.** `N(0, σ² K)`, Mathlib's `multivariateGaussian 0 (σ² • K)`.
When `σ² K` is positive semidefinite (for example `σ² ≥ 0` and `K` a cluster relationship
matrix of a positive semidefinite `A`) it is the Gaussian law with covariance `σ² K`; otherwise
Mathlib's convention makes it the Dirac mass at `0`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (1) (`g_j ~ MVN(0, σ_j² K)`). -/
noncomputable def randomEffectLaw (σ2 : ℝ) (K : Matrix κ κ ℝ) : Measure (EuclideanSpace ℝ κ) :=
  multivariateGaussian 0 (σ2 • K)

private theorem isProbabilityMeasure_randomEffectLaw (σ2 : ℝ) (K : Matrix κ κ ℝ) :
    IsProbabilityMeasure (randomEffectLaw σ2 K) := by
  unfold randomEffectLaw; infer_instance

omit [DecidableEq κ] in
private theorem isMarkovKernel_countKernel (n : κ → ℕ) (α s : ℝ) (t : κ → ℝ) :
    IsMarkovKernel (countKernel n α s t) :=
  ⟨fun x => by simp only [countKernel, Kernel.coe_mk, countLaw]; infer_instance⟩

/-- **Logit-linear mixed model.** The joint law of the random effect `g` and the allele counts
`Y` of Eq. (1), for cluster sizes `n`, dates `t`, covariance structure `K`, intercept `α`,
selection coefficient `s` and drift variance `σ²`: `N(0, σ² K) ⊗ countKernel n α s t` on
random effects and count vectors, so that `g ~ N(0, σ² K)` and, given `g`, the counts are
independent with `Y_m ~ Bin(2 n_m, p_m)` and `ln (p_m / (1 - p_m)) = α + s t_m + g_m`.
Directional selection is the alternative `s ≠ 0`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, "Testing for selection while
correcting for population structure", Eq. (1), and "Fitting the generalized linear mixed model
(GLMM)". -/
noncomputable def mixedModelLaw (n : κ → ℕ) (t : κ → ℝ) (K : Matrix κ κ ℝ) (α s σ2 : ℝ) :
    Measure (EuclideanSpace ℝ κ × (κ → ℕ)) :=
  randomEffectLaw σ2 K ⊗ₘ countKernel n α s t

variable {n : κ → ℕ} {t : κ → ℝ} {K : Matrix κ κ ℝ} {α s σ2 : ℝ}

/-- **The model's law is a probability measure.**

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (1). -/
theorem isProbabilityMeasure_mixedModelLaw :
    IsProbabilityMeasure (mixedModelLaw n t K α s σ2) := by
  have := isProbabilityMeasure_randomEffectLaw σ2 K
  have := isMarkovKernel_countKernel n α s t
  unfold mixedModelLaw
  infer_instance

/-- **The joint law of the random effect and the counts.** For every measurable set `A` of
random effects and every set `B` of count vectors, the model gives
`P(g ∈ A, Y ∈ B) = ∫_A countLaw n α s t x B dN(0, σ² K)(x)`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (1). -/
theorem mixedModelLaw_prod {A : Set (EuclideanSpace ℝ κ)} (hA : MeasurableSet A)
    (B : Set (κ → ℕ)) :
    mixedModelLaw n t K α s σ2 (A ×ˢ B) =
      ∫⁻ x in A, countLaw n α s t x B ∂randomEffectLaw σ2 K := by
  have := isProbabilityMeasure_randomEffectLaw σ2 K
  have := isMarkovKernel_countKernel n α s t
  rw [mixedModelLaw, Measure.compProd_apply_prod hA (Set.to_countable B).measurableSet]
  rfl

/-- **The random effect has law `N(0, σ² K)`.** The first marginal of the model's law is
`randomEffectLaw σ2 K`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (1). -/
theorem fst_mixedModelLaw : (mixedModelLaw n t K α s σ2).fst = randomEffectLaw σ2 K := by
  have := isProbabilityMeasure_randomEffectLaw σ2 K
  have := isMarkovKernel_countKernel n α s t
  exact Measure.fst_compProd _ _

/-- **Marginal law of the counts.** For every set `B` of count vectors, the model gives
`P(Y ∈ B) = ∫ countLaw n α s t x B dN(0, σ² K)(x)`: the counts follow the binomial mixture over
the random effect.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (1). -/
theorem snd_mixedModelLaw_apply (B : Set (κ → ℕ)) :
    (mixedModelLaw n t K α s σ2).snd B =
      ∫⁻ x, countLaw n α s t x B ∂randomEffectLaw σ2 K := by
  rw [Measure.snd_apply (Set.to_countable B).measurableSet, ← Set.univ_prod,
    mixedModelLaw_prod MeasurableSet.univ, Measure.restrict_univ]

/-- **Without selection the dates do not enter the model.** With `s = 0`, the model's law is
the same for any two vectors of dates.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (1) and the test of `s ≠ 0`. -/
theorem mixedModelLaw_slope_zero (t' : κ → ℝ) :
    mixedModelLaw n t K α 0 σ2 = mixedModelLaw n t' K α 0 σ2 := by
  have : countKernel n α 0 t = countKernel n α 0 t' := by
    ext x : 1
    simp [countKernel, countLaw, linearPredictor]
  rw [mixedModelLaw, mixedModelLaw, this]

/-- **Covariance of the random effects.** With `K` positive semidefinite and `σ² ≥ 0`, the
random effects of the model satisfy `cov(g_m, g_m') = σ² K_mm'`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (1). -/
theorem covariance_mixedModelLaw (hK : K.PosSemidef) (hσ : 0 ≤ σ2) (m m' : κ) :
    cov[fun z => z.1 m, fun z => z.1 m'; mixedModelLaw n t K α s σ2] = σ2 * K m m' := by
  have hS : (σ2 • K).PosSemidef := hK.smul hσ
  have e := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ κ)) hS m m'
  rw [← randomEffectLaw, ← fst_mixedModelLaw (n := n) (t := t) (α := α) (s := s),
    Measure.fst, covariance_map (by fun_prop) (by fun_prop) measurable_fst.aemeasurable] at e
  simpa [Function.comp_def] using e

/-- **Mean log-odds of a cluster's frequency.** Under the model,
`𝔼[ln (p_m / (1 - p_m))] = α + s t_m`: the random effect has mean `0`, so the mean log-odds is
the fixed effect.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (1). -/
theorem integral_log_frequency_div (m : κ) :
    ∫ z, Real.log (frequency α s t z.1 m / (1 - frequency α s t z.1 m))
      ∂mixedModelLaw n t K α s σ2 = α + s * t m := by
  have := isProbabilityMeasure_mixedModelLaw (n := n) (t := t) (K := K) (α := α) (s := s)
    (σ2 := σ2)
  simp_rw [log_frequency_div]
  have hint0 : Integrable (fun x : EuclideanSpace ℝ κ => x m) (randomEffectLaw σ2 K) := by
    simpa [randomEffectLaw] using
      (EuclideanSpace.proj m : EuclideanSpace ℝ κ →L[ℝ] ℝ).integrable_comp
        (IsGaussian.integrable_id (μ := multivariateGaussian 0 (σ2 • K)))
  rw [← fst_mixedModelLaw (n := n) (t := t) (α := α) (s := s), Measure.fst] at hint0
  have hint : Integrable (fun z : EuclideanSpace ℝ κ × (κ → ℕ) => z.1 m)
      (mixedModelLaw n t K α s σ2) :=
    (integrable_map_measure (by fun_prop) measurable_fst.aemeasurable).1 hint0
  have hmean : ∫ z, z.1 m ∂mixedModelLaw n t K α s σ2 = 0 := by
    rw [← integral_map (f := fun x : EuclideanSpace ℝ κ => x m) measurable_fst.aemeasurable
      (by fun_prop), ← Measure.fst, fst_mixedModelLaw, randomEffectLaw]
    have := (EuclideanSpace.proj m : EuclideanSpace ℝ κ →L[ℝ] ℝ).integral_comp_comm
      (IsGaussian.integrable_id (μ := multivariateGaussian 0 (σ2 • K)))
    simpa [integral_id_multivariateGaussian] using this
  rw [integral_add (integrable_const _) hint, integral_const, hmean]
  simp

/-- **Variance of the log-odds of a cluster's frequency.** With `K` positive semidefinite and
`σ² ≥ 0`, the model gives `Var(ln (p_m / (1 - p_m))) = σ² K_mm`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (1). -/
theorem variance_log_frequency_div (hK : K.PosSemidef) (hσ : 0 ≤ σ2) (m : κ) :
    Var[fun z => Real.log (frequency α s t z.1 m / (1 - frequency α s t z.1 m));
      mixedModelLaw n t K α s σ2] = σ2 * K m m := by
  have := isProbabilityMeasure_mixedModelLaw (n := n) (t := t) (K := K) (α := α) (s := s)
    (σ2 := σ2)
  simp_rw [log_frequency_div]
  have hm : AEMeasurable (fun z : EuclideanSpace ℝ κ × (κ → ℕ) => z.1 m)
      (mixedModelLaw n t K α s σ2) := by fun_prop
  rw [variance_const_add hm.aestronglyMeasurable, ← covariance_self hm,
    covariance_mixedModelLaw hK hσ]

end Model

/-! ### Constant selection gives a linear trend on the logit scale -/

/-- **Haploid selection follows the logit-linear trend.** For two haploid types with constant
positive fitnesses `w` and positive initial frequencies `p₀` summing to `1`, the frequency of
type `true` after `k` generations of selection is `σ(α + s k)`, with the initial log-odds
`α = ln (p₀ / (1 - p₀))` of type `true` and `s = ln (w_true / w_false)`: the frequency of the
fixed effect of Eq. (1) with no random effect, at date `k`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, the logit transformation after
Eq. (1), citing T. Taus, A. Futschik and C. Schlötterer, Mol. Biol. Evol. 34 (2017), 3023–3034,
and J. F. Crow, *An Introduction to Population Genetics Theory*. -/
theorem iterate_select_true_eq_sigmoid {w p₀ : Bool → ℝ} (hw : ∀ i, 0 < w i)
    (hp₀ : ∀ i, 0 < p₀ i) (hsum : ∑ i, p₀ i = 1) (k : ℕ) :
    (fun p => MathlibExt.Biology.PopulationGenetics.Selection.select p w)^[k] p₀ true =
      Real.sigmoid (Real.log (p₀ true / (1 - p₀ true)) + k * Real.log (w true / w false)) := by
  set q := (fun p => MathlibExt.Biology.PopulationGenetics.Selection.select p w)^[k] p₀ true
  have hq : q = p₀ true * w true ^ k / (p₀ true * w true ^ k + p₀ false * w false ^ k) := by
    simp only [q, MathlibExt.Biology.PopulationGenetics.Selection.iterate_select hw
      (fun i => (hp₀ i).le) hsum k true, Fintype.sum_bool]
  have ha : 0 < p₀ true * w true ^ k := mul_pos (hp₀ true) (pow_pos (hw true) k)
  have hb : 0 < p₀ false * w false ^ k := mul_pos (hp₀ false) (pow_pos (hw false) k)
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one (by positivity)]; linarith
  rw [← MathlibExt.Biology.PopulationGenetics.Selection.log_odds_iterate_select hw hp₀ hsum k]
  rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (div_pos hq0 (by linarith))]
  field_simp
  ring

/-! ### Share of variance explained by directional selection -/

/-- **Share of logit-scale variance explained by the trend.** For a selection coefficient `s`,
a variance `v` of the sampling dates and a drift variance `σ²`,
`s² v / (s² v + σ²)`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, "Proportion of variance explained
by directional selection", Eq. (2). -/
noncomputable def varianceShare (s v σ2 : ℝ) : ℝ := s ^ 2 * v / (s ^ 2 * v + σ2)

/-- **The variance share is nonnegative.** For `v ≥ 0` and `σ² ≥ 0`, `0 ≤ s² v / (s² v + σ²)`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (2). -/
theorem varianceShare_nonneg (s : ℝ) {v σ2 : ℝ} (hv : 0 ≤ v) (hσ : 0 ≤ σ2) :
    0 ≤ varianceShare s v σ2 := by
  unfold varianceShare; positivity

/-- **The variance share is below one.** For `v ≥ 0` and `σ² > 0`, `s² v / (s² v + σ²) < 1`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (2). -/
theorem varianceShare_lt_one (s : ℝ) {v σ2 : ℝ} (hv : 0 ≤ v) (hσ : 0 < σ2) :
    varianceShare s v σ2 < 1 := by
  unfold varianceShare
  rw [div_lt_one (by positivity)]
  linarith

/-- **The variance share vanishes exactly without selection.** For `v > 0` and `σ² ≥ 0`,
`s² v / (s² v + σ²) = 0` exactly when `s = 0`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (2). -/
theorem varianceShare_eq_zero_iff {s v σ2 : ℝ} (hv : 0 < v) (hσ : 0 ≤ σ2) :
    varianceShare s v σ2 = 0 ↔ s = 0 := by
  unfold varianceShare
  constructor
  · intro h
    by_contra hs
    have h1 : 0 < s ^ 2 * v := mul_pos (by positivity) hv
    have h2 : 0 < s ^ 2 * v / (s ^ 2 * v + σ2) := div_pos h1 (by linarith)
    exact h2.ne' h
  · rintro rfl; simp

/-- **Variance of the logit-scale predictor at a random date.** For independent square-integrable
random variables `T` (a date) and `G` (a random effect) under a probability measure,
`Var(α + s T + G) = s² Var(T) + Var(G)`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (2) (its denominator). -/
theorem variance_linear_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T G : Ω → ℝ} (hT : MemLp T 2 P) (hG : MemLp G 2 P)
    (hind : IndepFun T G P) (α s : ℝ) :
    Var[fun ω => α + s * T ω + G ω; P] = s ^ 2 * Var[T; P] + Var[G; P] := by
  have hsT : MemLp (fun ω => s * T ω) 2 P := hT.const_mul s
  have hind' : IndepFun (fun ω => s * T ω) G P := by
    simpa [Function.comp_def] using hind.comp (measurable_const_mul s) measurable_id
  have hae : AEStronglyMeasurable (fun ω => s * T ω + G ω) P :=
    (hsT.add hG).aestronglyMeasurable
  have e : (fun ω => α + s * T ω + G ω) = fun ω => α + (s * T ω + G ω) := by
    funext ω; ring
  rw [e, variance_const_add hae]
  have h2 := hind'.variance_add hsT hG
  rw [show (fun ω => s * T ω + G ω) = (fun ω => s * T ω) + G from rfl, h2, variance_const_mul]

/-- **Eq. (2) is a ratio of variances.** For independent square-integrable random variables `T`
and `G` under a probability measure, `varianceShare s Var(T) Var(G)` is
`Var(s T) / Var(α + s T + G)`, the share of the variance of `α + s T + G` due to `s T`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (2). -/
theorem varianceShare_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T G : Ω → ℝ} (hT : MemLp T 2 P) (hG : MemLp G 2 P)
    (hind : IndepFun T G P) (α s : ℝ) :
    varianceShare s Var[T; P] Var[G; P] =
      Var[fun ω => s * T ω; P] / Var[fun ω => α + s * T ω + G ω; P] := by
  rw [variance_linear_add hT hG hind, variance_const_mul, varianceShare]

end Domains.Biology.PopulationGenetics.LogitLinearMixedModel
