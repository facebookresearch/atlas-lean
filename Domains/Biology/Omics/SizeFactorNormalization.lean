/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MedianOfMeans
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Size-factor scaling and the log(x+1) transform of single-cell counts

A count matrix `C : Fin n → Fin g → ℕ` records in `C i j` the number of unique molecules of
gene `j` observed in cell `i`; the count depth of cell `i` is `d i = ∑ j, C i j`. Global scaling
normalization divides row `i` by a positive size factor `s i`, and the normalized matrix is then
mapped entrywise by `x ↦ log (x + 1)`. `sizeFactorNormalization C` records these maps and the
three size-factor choices of Luecken and Theis (2019, "Normalization"):

* count-depth scaling, `s i = d i / K`, with `K = 10⁶` for counts per million and `K` the
  sample median of the depths for the median-depth convention;
* the high-count filtered variant of Weinreb et al., which keeps the genes `G` that carry less
  than `5%` of the counts of every cell and takes `s i = (∑ j ∈ G, C i j) / K`;
* pooling-based estimation (Lun, Bach and Marioni 2016): the counts are divided by positive
  adjustment factors `t i`, summed over each pool of cells and divided gene by gene by the
  average over all cells; the median of these ratios over the genes estimates the pool's size
  factor, and the cell size factors are fitted to the pools by least squares.

## Main definitions

* `sizeFactorNormalization C`: the record of the count depths, the normalization by size
  factors, the size factors of the three methods, and the log transform.

## Main results

* `normalize_eq_zero_iff`, `logTransform_normalize_eq_zero_iff`: global scaling with positive
  size factors keeps the zero pattern of the counts, before and after the log transform.
* `logTransform_normalize_sub`, `dist_logTransform_normalize`: differences, and distances, of
  log-transformed values are log ratios of the offset normalized values.
* `continuousOn_log_add_one_and_tendsto_log`: the offset keeps the transform finite and
  continuous at zero, unlike `log` itself.
* `countDepthSizeFactor_pos_iff`, `sum_normalize_countDepthSizeFactor`, `medianDepth_pos`: for
  `K > 0`, count-depth size factors are positive exactly on cells of positive depth, and the
  normalized row of a cell of positive depth sums to `K`; the median depth is positive when there
  is a cell and every depth is positive.
* `mem_retainedGenes_iff`, `filteredSizeFactor_pos_iff`: the `5%` filter, and positivity of the
  filtered size factors.
* `poolFits_expected`: with positive adjustment factors and pools that determine a vector from
  its pool sums, pooling-based estimation applied to expected counts in which fewer than half the
  genes are differentially expressed and none is silent in every cell recovers the cell-specific
  biases up to one common factor.

The statistical effects of the transform on count data are results about `log (1 + X)` for a
random variable `X ≥ 0`, in `MathlibExt.Probability.LogOneAddMoments`: it damps the variance
(`ProbabilityTheory.variance_log_one_add_le`, strictly for `Var X > 0`), it does not remove its
dependence on the mean (for Poisson counts the variance of `log (1 + N)` is positive and tends to
`0` as the mean grows, `ProbabilityTheory.not_exists_variance_log_one_add_poissonMeasure_eq_const`),
and it reduces the skewness, strictly unless `X` takes at most two values
(`ProbabilityTheory.skewness_log_one_add_le`, `ProbabilityTheory.skewness_log_one_add_lt`).

## References

* M. D. Luecken and F. J. Theis, *Current best practices in single-cell RNA-seq analysis: a
  tutorial*, Mol. Syst. Biol. 15 (2019), e8746, "Normalization" and "Stages of pre-processed
  data".
* A. T. L. Lun, K. Bach and J. C. Marioni, *Pooling across cells to normalize single-cell RNA
  sequencing data with many zero counts*, Genome Biol. 17 (2016), 75, "Summation and
  deconvolution with linear equations" and "Clustering to weaken the non-DE assumption".
* C. Weinreb, S. Wolock and A. M. Klein, *SPRING: a kinetic interface for visualizing high
  dimensional single-cell expression data*, Bioinformatics 34 (2018), 1246–1248: the `5%` filter,
  as Luecken and Theis describe it.
-/

@[expose] public section

open Finset Filter Topology MathlibExt.Probability.MedianOfMeans

namespace Domains.Biology.Omics.SizeFactorNormalization

variable {n g : ℕ}

-- The record of the global scaling normalization of a count matrix with `n` cells and `g` genes:
-- the count depths, the normalization by a vector of size factors, the size factors of
-- count-depth scaling, of the high-count filtered variant and of pooling-based estimation, and
-- the log transform. It constrains nothing; `sizeFactorNormalization` defines its entries. It is
-- left without a docstring on purpose, so that `sizeFactorNormalization` is the one documented
-- definition that states the page.
@[nolint docBlame]
structure ScalingNormalization (n g : ℕ) where
  /-- `depth i`, the count depth of cell `i`. -/
  depth : Fin n → ℕ
  /-- `normalize s i j`, the count of gene `j` in cell `i` divided by the size factor `s i`. -/
  normalize : (Fin n → ℝ) → Fin n → Fin g → ℝ
  /-- `countDepthSizeFactor K i`, the count-depth size factor `depth i / K`. -/
  countDepthSizeFactor : ℝ → Fin n → ℝ
  /-- `medianDepth`, the sample median of the count depths. -/
  medianDepth : ℝ
  /-- `retainedGenes`, the genes that carry less than `5%` of the counts of every cell. -/
  retainedGenes : Finset (Fin g)
  /-- `retainedDepth i`, the counts of cell `i` in the retained genes. -/
  retainedDepth : Fin n → ℕ
  /-- `filteredSizeFactor K i`, the filtered size factor `retainedDepth i / K`. -/
  filteredSizeFactor : ℝ → Fin n → ℝ
  /-- `pooledSizeFactors t P`, the least-squares fits of pooling-based estimation with
  adjustment factors `t` and pools `P`. -/
  pooledSizeFactors : (Fin n → ℝ) → Finset (Finset (Fin n)) → Set (Fin n → ℝ)
  /-- `logTransform x i j = log (x i j + 1)`. -/
  logTransform : (Fin n → Fin g → ℝ) → Fin n → Fin g → ℝ

/-! ### Pooling-based estimation on a real expression profile -/

-- The ratio, for gene `j`, of the summed adjusted expression `∑ i ∈ S, y i j / t i` of the pool
-- `S` to the average adjusted expression `(∑ i, y i j / t i) / n` of all cells (Lun, Bach and
-- Marioni 2016, `r_ik = v_ik / u_i`).
@[nolint docBlame]
noncomputable def poolRatio (y : Fin n → Fin g → ℝ) (t : Fin n → ℝ) (S : Finset (Fin n))
    (j : Fin g) : ℝ :=
  (∑ i ∈ S, y i j / t i) / ((∑ i, y i j / t i) / n)

-- The estimated size factor of the pool `S`: the sample median over the genes of `poolRatio`.
@[nolint docBlame]
noncomputable def poolFactor (y : Fin n → Fin g → ℝ) (t : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  sampleMedian (poolRatio y t S)

-- The residual sum of squares of the size factors `s` in the linear system
-- `∑ i ∈ S, s i / t i = poolFactor y t S`, one equation for each pool `S ∈ P`.
@[nolint docBlame]
noncomputable def poolResidual (y : Fin n → Fin g → ℝ) (t : Fin n → ℝ)
    (P : Finset (Finset (Fin n))) (s : Fin n → ℝ) : ℝ :=
  ∑ S ∈ P, (∑ i ∈ S, s i / t i - poolFactor y t S) ^ 2

-- The least-squares fits of the size factors to the pools: the minimizers of `poolResidual`.
@[nolint docBlame]
def poolFits (y : Fin n → Fin g → ℝ) (t : Fin n → ℝ) (P : Finset (Finset (Fin n))) :
    Set (Fin n → ℝ) :=
  {s | ∀ s', poolResidual y t P s ≤ poolResidual y t P s'}

-- The genes that carry less than `5%` of the counts of every cell, `20 * C i j < d i` being
-- `C i j < 0.05 * d i` in exact arithmetic (`mem_retainedGenes_iff`).
@[nolint docBlame]
def retainedGenes (C : Fin n → Fin g → ℕ) : Finset (Fin g) :=
  univ.filter fun j => ∀ i, 20 * C i j < ∑ j', C i j'

/-- **Size-factor scaling and the log(x+1) transform of single-cell counts.** For a count matrix
`C : Fin n → Fin g → ℕ`, `C i j` the number of unique molecules of gene `j` observed in cell
`i`, `sizeFactorNormalization C` records:

* `depth i = ∑ j, C i j`, the count depth of cell `i`;
* `normalize s i j = C i j / s i`, global scaling normalization by size factors `s`, meant for
  positive `s i`;
* `countDepthSizeFactor K i = depth i / K`, count-depth scaling, for a constant `K`, meant for
  `K > 0` and `depth i > 0`; `K = 10⁶` gives counts per million and `K = medianDepth` the
  median-depth convention;
* `medianDepth`, the sample median of the depths (`sampleMedian`, the upper of the two middle
  values when `n` is even, where R's `median` and NumPy's `median` average them, and `0` when
  there is no cell);
* `retainedGenes`, the set `G = {j | ∀ i, C i j < 0.05 * depth i}` of the genes that carry less
  than `5%` of the counts of every cell, and `retainedDepth i = ∑ j ∈ G, C i j`;
* `filteredSizeFactor K i = retainedDepth i / K`, the high-count filtered variant, meant for
  `K > 0` and `retainedDepth i > 0`;
* `pooledSizeFactors t P`, pooling-based estimation with adjustment factors `t` (meant to be
  positive, the depths in the source) and a finite family `P` of pools of cells: the size
  factors `s` that minimize `∑ S ∈ P, (∑ i ∈ S, s i / t i - f S) ^ 2`, where `f S` is the sample
  median over the genes `j` of `(∑ i ∈ S, C i j / t i) / ((∑ i, C i j / t i) / n)`, with the
  `sampleMedian` convention of `medianDepth` (the upper middle value when `g` is even, where R
  and NumPy average the two middle values); a gene whose adjusted counts `C i j / t i` sum to `0`
  gets the ratio `0` and still counts in the median;
* `logTransform x i j = log (x i j + 1)`, the entrywise log transform.

Lean's `x / 0 = 0` makes every entry total; the conditions above are those the source requires
of a size factor.

Sources: M. D. Luecken and F. J. Theis, Mol. Syst. Biol. 15 (2019), e8746, "Normalization";
A. T. L. Lun, K. Bach and J. C. Marioni, Genome Biol. 17 (2016), 75, "Summation and
deconvolution with linear equations". -/
noncomputable def sizeFactorNormalization (C : Fin n → Fin g → ℕ) : ScalingNormalization n g where
  depth i := ∑ j, C i j
  normalize s i j := C i j / s i
  countDepthSizeFactor K i := (∑ j, C i j : ℕ) / K
  medianDepth := sampleMedian fun i => ((∑ j, C i j : ℕ) : ℝ)
  retainedGenes := retainedGenes C
  retainedDepth i := ∑ j ∈ retainedGenes C, C i j
  filteredSizeFactor K i := (∑ j ∈ retainedGenes C, C i j : ℕ) / K
  pooledSizeFactors t P := poolFits (fun i j => (C i j : ℝ)) t P
  logTransform x i j := Real.log (x i j + 1)

variable (C : Fin n → Fin g → ℕ)

@[simp] lemma depth_apply (i : Fin n) : (sizeFactorNormalization C).depth i = ∑ j, C i j := rfl

@[simp] lemma normalize_apply (s : Fin n → ℝ) (i : Fin n) (j : Fin g) :
    (sizeFactorNormalization C).normalize s i j = C i j / s i := rfl

@[simp] lemma countDepthSizeFactor_apply (K : ℝ) (i : Fin n) :
    (sizeFactorNormalization C).countDepthSizeFactor K i =
      ((sizeFactorNormalization C).depth i : ℝ) / K := rfl

lemma medianDepth_eq :
    (sizeFactorNormalization C).medianDepth =
      sampleMedian fun i => ((sizeFactorNormalization C).depth i : ℝ) := rfl

@[simp] lemma retainedGenes_eq : (sizeFactorNormalization C).retainedGenes = retainedGenes C :=
  rfl

@[simp] lemma retainedDepth_apply (i : Fin n) :
    (sizeFactorNormalization C).retainedDepth i = ∑ j ∈ retainedGenes C, C i j := rfl

@[simp] lemma filteredSizeFactor_apply (K : ℝ) (i : Fin n) :
    (sizeFactorNormalization C).filteredSizeFactor K i =
      ((sizeFactorNormalization C).retainedDepth i : ℝ) / K := rfl

@[simp] lemma pooledSizeFactors_eq (t : Fin n → ℝ) (P : Finset (Finset (Fin n))) :
    (sizeFactorNormalization C).pooledSizeFactors t P = poolFits (fun i j => (C i j : ℝ)) t P :=
  rfl

@[simp] lemma logTransform_apply (x : Fin n → Fin g → ℝ) (i : Fin n) (j : Fin g) :
    (sizeFactorNormalization C).logTransform x i j = Real.log (x i j + 1) := rfl

/-! ### The zero pattern -/

/-- **Global scaling keeps the zero pattern.** With positive size factors `s`, the normalized
count `C i j / s i` of `sizeFactorNormalization C` is zero exactly when the count `C i j` is
zero (Luecken and Theis 2019, "Stages of pre-processed data"). -/
theorem normalize_eq_zero_iff {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) (i : Fin n) (j : Fin g) :
    (sizeFactorNormalization C).normalize s i j = 0 ↔ C i j = 0 := by
  simp [(hs i).ne']

lemma normalize_nonneg {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) (i : Fin n) (j : Fin g) :
    0 ≤ (sizeFactorNormalization C).normalize s i j := by
  simp only [normalize_apply]
  exact div_nonneg (Nat.cast_nonneg _) (hs i).le

/-- **The log transform keeps the zero pattern.** With positive size factors `s`, the
log-transformed normalized count `log (C i j / s i + 1)` of `sizeFactorNormalization C` is zero
exactly when the count `C i j` is zero, as `log (0 + 1) = 0` (Luecken and Theis 2019, "Stages of
pre-processed data"). -/
theorem logTransform_normalize_eq_zero_iff {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) (i : Fin n)
    (j : Fin g) :
    (sizeFactorNormalization C).logTransform ((sizeFactorNormalization C).normalize s) i j = 0 ↔
      C i j = 0 := by
  rw [logTransform_apply, ← normalize_eq_zero_iff C hs i j]
  have h0 := normalize_nonneg C hs i j
  constructor
  · intro h
    rcases Real.log_eq_zero.mp h with h | h | h <;> linarith
  · intro h
    rw [h, zero_add, Real.log_one]

/-! ### Log ratios -/

/-- **Differences of log-transformed values are log ratios.** With positive size factors `s`,
for cells `i`, `i'` and a gene `j`, writing `x = C i j / s i` and `x' = C i' j / s i'` for the
normalized counts of `sizeFactorNormalization C`,
`log (x + 1) - log (x' + 1) = log ((x + 1) / (x' + 1))` (Luecken and Theis 2019,
"Normalization"). -/
theorem logTransform_normalize_sub {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) (i i' : Fin n)
    (j : Fin g) :
    (sizeFactorNormalization C).logTransform ((sizeFactorNormalization C).normalize s) i j -
        (sizeFactorNormalization C).logTransform ((sizeFactorNormalization C).normalize s) i' j =
      Real.log (((sizeFactorNormalization C).normalize s i j + 1) /
        ((sizeFactorNormalization C).normalize s i' j + 1)) := by
  simp only [logTransform_apply]
  rw [Real.log_div (by linarith [normalize_nonneg C hs i j])
    (by linarith [normalize_nonneg C hs i' j])]

/-- **Distances in the transformed space measure fold changes.** With positive size factors
`s`, for cells `i`, `i'` and a gene `j`, writing `x = C i j / s i` and `x' = C i' j / s i'` for
the normalized counts of `sizeFactorNormalization C`, the distance between `log (x + 1)` and
`log (x' + 1)` is `|log ((x + 1) / (x' + 1))|`, the absolute log fold change of the offset
values (Luecken and Theis 2019, "Normalization"). -/
theorem dist_logTransform_normalize {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) (i i' : Fin n)
    (j : Fin g) :
    dist ((sizeFactorNormalization C).logTransform ((sizeFactorNormalization C).normalize s) i j)
        ((sizeFactorNormalization C).logTransform ((sizeFactorNormalization C).normalize s) i'
          j) =
      |Real.log (((sizeFactorNormalization C).normalize s i j + 1) /
        ((sizeFactorNormalization C).normalize s i' j + 1))| := by
  rw [Real.dist_eq, logTransform_normalize_sub C hs]

/-- **The offset keeps the transform finite at zero.** The map `x ↦ log (x + 1)` of the log
transform is continuous on `[0, ∞)`, with value `0` at `0`, whereas `log x` tends to `-∞` as
`x` decreases to `0` (Luecken and Theis 2019, "Normalization"). -/
theorem continuousOn_log_add_one_and_tendsto_log :
    ContinuousOn (fun x : ℝ => Real.log (x + 1)) (Set.Ici 0) ∧ Real.log (0 + 1) = 0 ∧
      Tendsto Real.log (𝓝[>] 0) atBot := by
  refine ⟨?_, by simp, Real.tendsto_log_nhdsGT_zero⟩
  refine ContinuousOn.log (by fun_prop) fun x hx => ?_
  have : (0 : ℝ) ≤ x := hx
  linarith

/-! ### Count-depth scaling -/

/-- **Count-depth size factors are positive on cells of positive depth.** For `K > 0`, the
count-depth size factor `depth i / K` of `sizeFactorNormalization C` is positive exactly when
the count depth `depth i = ∑ j, C i j` of cell `i` is (Luecken and Theis 2019,
"Normalization"). -/
theorem countDepthSizeFactor_pos_iff {K : ℝ} (hK : 0 < K) (i : Fin n) :
    0 < (sizeFactorNormalization C).countDepthSizeFactor K i ↔
      0 < (sizeFactorNormalization C).depth i := by
  rw [countDepthSizeFactor_apply, div_pos_iff_of_pos_right hK, Nat.cast_pos]

/-- **Count-depth scaling gives counts per `K`.** For `K > 0` and a cell `i` of positive count
depth, the normalized counts `C i j / (depth i / K)` of `sizeFactorNormalization C` sum to `K`
over the genes; with `K = 10⁶` they are counts per million (Luecken and Theis 2019,
"Normalization"). -/
theorem sum_normalize_countDepthSizeFactor {K : ℝ} (hK : 0 < K) {i : Fin n}
    (hi : 0 < (sizeFactorNormalization C).depth i) :
    ∑ j, (sizeFactorNormalization C).normalize
      ((sizeFactorNormalization C).countDepthSizeFactor K) i j = K := by
  have hd : (0 : ℝ) < ((sizeFactorNormalization C).depth i : ℝ) := by exact_mod_cast hi
  simp only [normalize_apply, countDepthSizeFactor_apply, depth_apply] at hd ⊢
  rw [← Finset.sum_div, ← Nat.cast_sum]
  field_simp

/-- **The median depth is positive.** If there is at least one cell and every cell has positive
count depth, then the sample median `medianDepth` of the depths of `sizeFactorNormalization C`
is positive, so `K = medianDepth` is an admissible constant of count-depth scaling (Luecken and
Theis 2019, "Normalization"). -/
theorem medianDepth_pos (hn : 0 < n) (hd : ∀ i, 0 < (sizeFactorNormalization C).depth i) :
    0 < (sizeFactorNormalization C).medianDepth := by
  have hne : (univ : Finset (Fin n)).Nonempty := univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  set d : Fin n → ℕ := fun i => (sizeFactorNormalization C).depth i with hd_def
  have hm : 0 < univ.inf' hne d := (Finset.lt_inf'_iff _).mpr fun i _ => hd i
  have hlo (i : Fin n) : ((univ.inf' hne d : ℕ) : ℝ) ≤ d i := by
    exact_mod_cast Finset.inf'_le d (mem_univ i)
  have hhi (i : Fin n) : (d i : ℝ) ≤ ((univ.sup d : ℕ) : ℝ) := by
    exact_mod_cast Finset.le_sup (f := d) (mem_univ i)
  have hmem := sampleMedian_mem_Icc (fun i => (d i : ℝ)) (a := ((univ.inf' hne d : ℕ) : ℝ))
    (b := ((univ.sup d : ℕ) : ℝ)) (by
      rw [Finset.card_eq_zero.mpr (Finset.filter_false_of_mem fun i _ => by
        simp [Set.mem_Icc, hlo i, hhi i])]
      simpa using hn)
  rw [medianDepth_eq]
  exact lt_of_lt_of_le (by exact_mod_cast hm) hmem.1

/-! ### The high-count filtered variant -/

/-- **The 5% filter.** A gene `j` is retained by `sizeFactorNormalization C` exactly when it
carries less than `5%` of the counts of every cell: `C i j < 0.05 * depth i` for every `i`
(Luecken and Theis 2019, "Normalization"). -/
theorem mem_retainedGenes_iff (j : Fin g) :
    j ∈ (sizeFactorNormalization C).retainedGenes ↔
      ∀ i, (C i j : ℝ) < 0.05 * ((sizeFactorNormalization C).depth i : ℝ) := by
  simp only [retainedGenes_eq, retainedGenes, mem_filter, mem_univ, true_and, depth_apply]
  refine forall_congr' fun i => ?_
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_ofNat]
  constructor <;> intro h <;> linarith

/-- **Filtered size factors are positive on cells of positive retained depth.** For `K > 0`,
the filtered size factor `retainedDepth i / K` of `sizeFactorNormalization C` is positive
exactly when the counts `retainedDepth i = ∑ j ∈ retainedGenes, C i j` of cell `i` in the
retained genes are (Luecken and Theis 2019, "Normalization"). -/
theorem filteredSizeFactor_pos_iff {K : ℝ} (hK : 0 < K) (i : Fin n) :
    0 < (sizeFactorNormalization C).filteredSizeFactor K i ↔
      0 < (sizeFactorNormalization C).retainedDepth i := by
  rw [filteredSizeFactor_apply, div_pos_iff_of_pos_right hK, Nat.cast_pos]

/-! ### Recovery from expected counts -/

/-- **Pooling-based estimation recovers the biases from expected counts while fewer than half
the genes are differentially expressed.** Let `θ i` be the cell-specific biases, `t i > 0` the
adjustment factors, and `μ i j` the expected number of transcripts of gene `j` in cell `i`, so
that `θ i * μ i j` is the expected count. Suppose that

* no gene is silent in every cell, `∃ i, 0 < μ i j` (such systematic zeros are removed before
  normalization: Lun, Bach and Marioni (2016), "The origin of zero counts in scRNA-seq data");
* fewer than half of the `g` genes are differentially expressed between cells,
  `2 * #{j | ∃ i i', μ i j ≠ μ i' j} < g`;
* the pools `P` determine a vector from its pool sums: `∑ i ∈ S, a i = 0` for every `S ∈ P`
  only for `a = 0`.

Then `poolFits`, the pooling-based estimator of `sizeFactorNormalization` (whose
`pooledSizeFactors t P` is `poolFits` of the counts), applied to the expected counts has exactly
one least-squares fit, `fun i => θ i / c` with `c = (∑ k, θ k / t k) / n`: it recovers the biases
up to one common factor `1 / c`, which is positive when the biases are and there is a cell. The
expected counts follow the model of Lun, Bach and Marioni (2016), "Summation and deconvolution
with linear equations", and the condition on differential expression is that of their
"Clustering to weaken the non-DE assumption". `poolFits` solves the system of their equation (1)
by unweighted least squares over the pools `P`, without the low-weight equation for each single
cell ("Constructing the linear system by selecting cell pools") and the non-negativity constraint
("Obtaining sensible least-squares solutions") of their method. -/
theorem poolFits_expected {θ t : Fin n → ℝ} (ht : ∀ i, 0 < t i) {μ : Fin n → Fin g → ℝ}
    (hμ : ∀ j, ∃ i, 0 < μ i j)
    (hDE : 2 * (univ.filter fun j : Fin g => ∃ i i', μ i j ≠ μ i' j).card < g)
    {P : Finset (Finset (Fin n))}
    (hP : ∀ a : Fin n → ℝ, (∀ S ∈ P, ∑ i ∈ S, a i = 0) → a = 0) :
    poolFits (fun i j => θ i * μ i j) t P = {fun i => θ i / ((∑ k, θ k / t k) / n)} := by
  set c : ℝ := (∑ k, θ k / t k) / n with hc
  have hfactor (S : Finset (Fin n)) :
      poolFactor (fun i j => θ i * μ i j) t S = (∑ i ∈ S, θ i / t i) / c := by
    have hratio (j : Fin g) (hj : ∀ i i', μ i j = μ i' j) :
        poolRatio (fun i j => θ i * μ i j) t S j = (∑ i ∈ S, θ i / t i) / c := by
      obtain ⟨i₀, hi₀⟩ := hμ j
      have hsum (T : Finset (Fin n)) :
          ∑ i ∈ T, θ i * μ i j / t i = μ i₀ j * ∑ i ∈ T, θ i / t i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hj i i₀]
        ring
      simp only [poolRatio, hsum, hc]
      rw [mul_div_assoc (μ i₀ j) (∑ i, θ i / t i) (n : ℝ), mul_div_mul_left _ _ hi₀.ne']
    have hmem := sampleMedian_mem_Icc (poolRatio (fun i j => θ i * μ i j) t S)
      (a := (∑ i ∈ S, θ i / t i) / c) (b := (∑ i ∈ S, θ i / t i) / c) (by
        refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Finset.card_le_card fun j hj => ?_)) hDE
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        by_contra hcon
        simp only [not_exists, ne_eq, not_not] at hcon
        exact hj (by rw [hratio j hcon]; exact Set.left_mem_Icc.mpr le_rfl))
    exact le_antisymm hmem.2 hmem.1
  set sstar : Fin n → ℝ := fun i => θ i / c with hsstar
  have hstar (S : Finset (Fin n)) : ∑ i ∈ S, sstar i / t i = (∑ i ∈ S, θ i / t i) / c := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hsstar]
    ring
  have hres (s : Fin n → ℝ) : poolResidual (fun i j => θ i * μ i j) t P s =
      ∑ S ∈ P, (∑ i ∈ S, (s i - sstar i) / t i) ^ 2 := by
    unfold poolResidual
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [hfactor S, ← hstar S, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hzero : poolResidual (fun i j => θ i * μ i j) t P sstar = 0 := by
    rw [hres]
    simp
  have hnonneg (s : Fin n → ℝ) : 0 ≤ poolResidual (fun i j => θ i * μ i j) t P s := by
    rw [hres]
    positivity
  ext s
  simp only [poolFits, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hs
    have h0 : poolResidual (fun i j => θ i * μ i j) t P s = 0 :=
      le_antisymm (hzero ▸ hs sstar) (hnonneg s)
    rw [hres] at h0
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg fun S _ => sq_nonneg _).mp h0
    have ha := hP (fun i => (s i - sstar i) / t i) fun S hS =>
      (pow_eq_zero_iff two_ne_zero).mp (hterms S hS)
    funext i
    have hi := congrFun ha i
    simp only [Pi.zero_apply, div_eq_zero_iff, (ht i).ne', or_false, sub_eq_zero] at hi
    exact hi
  · rintro rfl s'
    rw [hzero]
    exact hnonneg s'

end Domains.Biology.Omics.SizeFactorNormalization
