/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.NegativeBinomialGeometricSum
public import MathlibExt.Probability.Distributions.LogNormal
public import MathlibExt.Probability.Statistics.ExactTests.TailPValue
public import MathlibExt.Probability.Statistics.MultipleTesting.Holm
public import MathlibExt.Probability.Statistics.MultipleTesting.BenjaminiHochberg

/-!
# Lognormal–negative binomial null for Tn-Seq read counts (FiTnEss)

In a transposon insertion sequencing (Tn-Seq) experiment, a gene with `N` usable TA insertion
sites has read counts `Y i` at its sites and total `∑ i, Y i`. The FiTnEss model of Poulsen et
al. for nonessential genes is hierarchical: the gene draws an inverse fitness `X = 1 / p` from a
mixing law (lognormal in the source), and given `X` its site counts are independent geometric
counts of failures before a success, with success probability `p`. Given `p`, the gene total is
negative binomial with size `N` (`measureReal_sum_eq_negBinomialPMF`); marginally it is a
lognormal mixture of negative binomial laws. A gene is tested by the lower-tail p-value of its
total under the null law for its number of sites. The p-values are adjusted across genes by
Holm's procedure (family-wise error) or the Benjamini–Hochberg procedure (false discovery rate),
and a gene is called essential when it is rejected in both replicates.

**Correction (derived).** The roadmap page takes `p ∈ (0, 1)` with `1 / p ~ LogNormal(μ, σ²)`, and
the source's geometric law needs `p ≤ 1`. For `σ ≠ 0` these are incompatible: the lognormal law
gives the event `1 / p ≤ 1`, that is `p ≥ 1`, positive probability
(`logNormalMeasure_siteSuccessProb_eq_one_pos`). This file caps the success probability: an inverse
fitness `x` gives `siteSuccessProb x = (max x 1)⁻¹`, which is `1 / x` when `x ≥ 1` and `1` (no reads
at the site) when `x ≤ 1`. When the mixing law puts no mass below `1`, the cap changes nothing
(`nullPMF_eq_of_ae_one_le`).

The mixing law `ν` is arbitrary; the source's null for genes with `N` sites, with the cap, is
`nullLaw (logNormalMeasure μ (σ ^ 2)) N`, with `μ` the mean and `σ ^ 2` the variance of the
logarithm of the inverse fitness. The source fits `(μ, σ)` per dataset by a truncated Cramér–von
Mises distance and computes the null by Monte Carlo sampling; neither step is formalized here, and
the null below is the exact mixture. The SI Appendix's Eq. (7) writes the strict `P(n* < n_g)`;
Materials and Methods ("the number of reads (n_g) or less") and the page use `≤`, which
`genePValues` follows.

## Main definitions

* `siteSuccessProb x = (max x 1)⁻¹`: the capped per-site success probability of an inverse
  fitness `x`.
* `nullPMF ν N n = ∫ x, negBinomialPMF N (siteSuccessProb x) n ∂ν` and `nullLaw ν N`, the measure
  on `ℕ` with these masses: the null law of the read total of a gene with `N` sites.
* `IsSiteCountModel μ ν X Y`: the hierarchical model, as the joint law of the inverse fitness `X`
  and the site counts `Y`.
* `genePValues ν N n`: the lower-tail p-values `lowerTail (nullLaw ν (N g)) (n g)` of `m` genes.
* `essentialCalls reject α ν₁ ν₂ N n₁ n₂`: the genes rejected by `reject` at level `α` in both
  replicates, with `reject = holmRejections` or `reject = bhRejections`.

## Main results

* `isProbabilityMeasure_nullLaw`, `nullLaw_real_singleton`, `nullLaw_zero_sites`.
* `measure_inverseFitness_mem_sum_siteCount_eq`, `hasLaw_sum_siteCount`,
  `hasLaw_inverseFitness`: in the hierarchical model, given the inverse fitness the gene total is
  negative binomial, the gene total has law `nullLaw ν N`, and the inverse fitness has law `ν`.
* `lowerTail_nullLaw`: the null CDF is `∫ x, ∑ k ≤ n, negBinomialPMF N (siteSuccessProb x) k ∂ν`
  (Eq. (4) of the SI Appendix).
* `logNormalMeasure_siteSuccessProb_eq_one_pos`: the cap binds with positive probability under a
  lognormal law with positive variance.
* `nullPMF_zero_le_lowerTail`, `antitone_nullPMF_zero`, `notMem_essentialCalls_holmRejections`,
  `notMem_essentialCalls_bhRejections`: every p-value of a gene with `N` sites is at least the
  null probability `∫ x, siteSuccessProb x ^ N ∂ν` of zero reads, which decreases in `N`; at any
  level `α ≥ 0` below it the gene is never called essential, whatever its read counts.
* `measure_essentialCalls_holmRejections_inter_nonempty_le`: if the nonessential genes' totals in
  the first replicate follow the null laws, the Holm calls include a nonessential gene with
  probability at most `α`.

## Source

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
doi:10.1073/pnas.1900570116 (PMC6525520): Results, "FiTnEss: A Statistical Model to Identify
Essential Genes", Materials and Methods, and SI Appendix, Eqs. (1)–(4) and (7).
-/

open MeasureTheory ProbabilityTheory Finset
open MathlibExt.Probability.Statistics.ExactTests MathlibExt.Probability.Statistics.MultipleTesting
open scoped NNReal ENNReal

namespace Domains.Biology.Omics.TnSeqFitnessNull

@[expose] public section

noncomputable section

/-! ### The capped per-site success probability -/

/-- **Capped per-site success probability.** For an inverse fitness `x : ℝ`,
`siteSuccessProb x = (max x 1)⁻¹`, the success probability `1 / x` of the geometric read count at
a TA site with the inverse fitness capped below at `1`. The cap is the derived correction
described in the module docstring.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
SI Appendix, Eqs. (1)–(2), with the cap derived here. -/
def siteSuccessProb (x : ℝ) : ℝ := (max x 1)⁻¹

/-- For every real `x`, `0 < siteSuccessProb x`.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
SI Appendix, Eq. (2) (derived for the capped parameter). -/
theorem siteSuccessProb_pos (x : ℝ) : 0 < siteSuccessProb x :=
  inv_pos.mpr (lt_of_lt_of_le one_pos (le_max_right x 1))

/-- For every real `x`, `siteSuccessProb x ≤ 1`.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
SI Appendix, Eq. (2) (derived for the capped parameter). -/
theorem siteSuccessProb_le_one (x : ℝ) : siteSuccessProb x ≤ 1 :=
  inv_le_one_of_one_le₀ (le_max_right x 1)

/-- For a real `x` with `1 ≤ x`, `siteSuccessProb x = x⁻¹`: the cap is inactive.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
SI Appendix, Eqs. (1)–(2). -/
theorem siteSuccessProb_of_one_le {x : ℝ} (hx : 1 ≤ x) : siteSuccessProb x = x⁻¹ := by
  rw [siteSuccessProb, max_eq_left hx]

/-- For every real `x`, `siteSuccessProb x = 1` if and only if `x ≤ 1`.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
SI Appendix, Eqs. (1)–(2) (derived for the capped parameter). -/
theorem siteSuccessProb_eq_one_iff {x : ℝ} : siteSuccessProb x = 1 ↔ x ≤ 1 := by
  rw [siteSuccessProb, inv_eq_one, max_eq_right_iff]

/-- The map `siteSuccessProb : ℝ → ℝ` is continuous.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
SI Appendix, Eqs. (1)–(2) (derived for the capped parameter). -/
theorem continuous_siteSuccessProb : Continuous siteSuccessProb :=
  (continuous_id.max continuous_const).inv₀ fun x =>
    (lt_of_lt_of_le one_pos (le_max_right x 1)).ne'

/-- **The cap binds under a lognormal law.** For a real `μ` and a log-variance `v ≠ 0`, the
lognormal law `logNormalMeasure μ v` gives the set `{x | siteSuccessProb x = 1}` (that is,
`x ≤ 1`) positive mass: an inverse fitness `1 / p_g` with this law is at most `1`, that is
`p_g ≥ 1`, with positive probability, so the page's `p_g ∈ (0, 1)` fails.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
SI Appendix, Eq. (1) (derived: the page's `p_g ∈ (0, 1)` is incompatible with it). -/
theorem logNormalMeasure_siteSuccessProb_eq_one_pos (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    0 < logNormalMeasure μ v {x | siteSuccessProb x = 1} := by
  have hset : {x : ℝ | siteSuccessProb x = 1} = Set.Iic 1 := by
    ext x
    simp [siteSuccessProb_eq_one_iff]
  rw [hset, logNormalMeasure, Measure.map_apply Real.measurable_exp measurableSet_Iic]
  have hpre : Real.exp ⁻¹' Set.Iic 1 = Set.Iic 0 := by
    ext y
    simp
  rw [hpre, pos_iff_ne_zero]
  intro h0
  have hvol := gaussianReal_absolutelyContinuous' μ hv h0
  simp at hvol

/-! ### Negative binomial masses at a capped parameter -/

/-- For natural numbers `N` and `n` and a real `x`,
`0 ≤ negBinomialPMF N (siteSuccessProb x) n`.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
SI Appendix, Eq. (3). -/
theorem negBinomialPMF_siteSuccessProb_nonneg (N n : ℕ) (x : ℝ) :
    0 ≤ negBinomialPMF N (siteSuccessProb x) n := by
  rw [negBinomialPMF_natCast_eq_choose]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (siteSuccessProb_pos x).le _))
    (pow_nonneg (sub_nonneg.mpr (siteSuccessProb_le_one x)) _)

private theorem hasSum_negBinomialPMF_siteSuccessProb (N : ℕ) (x : ℝ) :
    HasSum (fun n => negBinomialPMF N (siteSuccessProb x) n) 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp_rw [Nat.cast_zero, negBinomialPMF_zero_left]
    exact hasSum_ite_eq 0 1
  · exact hasSum_negBinomialPMF (by exact_mod_cast hN) (siteSuccessProb_pos x)
      (siteSuccessProb_le_one x)

private theorem negBinomialPMF_siteSuccessProb_le_one (N n : ℕ) (x : ℝ) :
    negBinomialPMF N (siteSuccessProb x) n ≤ 1 :=
  le_hasSum (hasSum_negBinomialPMF_siteSuccessProb N x) n fun j _ =>
    negBinomialPMF_siteSuccessProb_nonneg N j x

private theorem continuous_negBinomialPMF_siteSuccessProb (N n : ℕ) :
    Continuous fun x => negBinomialPMF N (siteSuccessProb x) n := by
  simp_rw [negBinomialPMF_natCast_eq_choose]
  exact (continuous_const.mul (continuous_siteSuccessProb.pow N)).mul
    ((continuous_const.sub continuous_siteSuccessProb).pow n)

private theorem integrable_negBinomialPMF_siteSuccessProb (ν : Measure ℝ) [IsFiniteMeasure ν]
    (N n : ℕ) : Integrable (fun x => negBinomialPMF N (siteSuccessProb x) n) ν :=
  Integrable.of_bound (continuous_negBinomialPMF_siteSuccessProb N n).aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (negBinomialPMF_siteSuccessProb_nonneg N n x)]
      exact negBinomialPMF_siteSuccessProb_le_one N n x)

/-! ### The null law of a gene total -/

/-- **Null mass of a gene total.** For a mixing law `ν` of the inverse fitness and natural numbers
`N` (sites) and `n` (reads),
`nullPMF ν N n = ∫ x, negBinomialPMF N (siteSuccessProb x) n ∂ν`: the negative binomial mass of
size `N` at the capped success probability, averaged over `ν`.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
SI Appendix, Eqs. (3)–(4). -/
def nullPMF (ν : Measure ℝ) (N n : ℕ) : ℝ :=
  ∫ x, negBinomialPMF N (siteSuccessProb x) n ∂ν

/-- **Null law of a gene total.** For a mixing law `ν` of the inverse fitness and a number `N` of
sites, `nullLaw ν N` is the measure on `ℕ` giving each `n` the mass
`ENNReal.ofReal (nullPMF ν N n)`.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
SI Appendix, Eq. (4). -/
def nullLaw (ν : Measure ℝ) (N : ℕ) : Measure ℕ :=
  Measure.sum fun n => ENNReal.ofReal (nullPMF ν N n) • Measure.dirac n

/-- For every measure `ν` on `ℝ` and natural numbers `N` and `n`, `0 ≤ nullPMF ν N n`.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
SI Appendix, Eq. (4). -/
theorem nullPMF_nonneg (ν : Measure ℝ) (N n : ℕ) : 0 ≤ nullPMF ν N n :=
  integral_nonneg fun x => negBinomialPMF_siteSuccessProb_nonneg N n x

private theorem hasSum_integral_negBinomialPMF_siteSuccessProb (ν : Measure ℝ)
    [IsFiniteMeasure ν] (N : ℕ) :
    HasSum (fun n => ∫ x, negBinomialPMF N (siteSuccessProb x) n ∂ν) (ν.real Set.univ) := by
  have h := hasSum_integral_of_dominated_convergence (μ := ν)
    (F := fun n x => negBinomialPMF N (siteSuccessProb x) n) (f := fun _ => (1 : ℝ))
    (fun n x => negBinomialPMF N (siteSuccessProb x) n)
    (fun n => (continuous_negBinomialPMF_siteSuccessProb N n).aestronglyMeasurable)
    (fun n => ae_of_all _ fun x =>
      (Real.norm_of_nonneg (negBinomialPMF_siteSuccessProb_nonneg N n x)).le)
    (ae_of_all _ fun x => (hasSum_negBinomialPMF_siteSuccessProb N x).summable)
    ((integrable_const (1 : ℝ)).congr (ae_of_all _ fun x =>
      (hasSum_negBinomialPMF_siteSuccessProb N x).tsum_eq.symm))
    (ae_of_all _ fun x => hasSum_negBinomialPMF_siteSuccessProb N x)
  rw [show ν.real Set.univ = ∫ _x, (1 : ℝ) ∂ν by simp]
  exact h

/-- For a probability measure `ν` on `ℝ` and a natural number `N`, the masses `nullPMF ν N n`,
`n : ℕ`, sum to `1`.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
SI Appendix, Eq. (4). -/
theorem hasSum_nullPMF (ν : Measure ℝ) [IsProbabilityMeasure ν] (N : ℕ) :
    HasSum (nullPMF ν N) 1 := by
  have h := hasSum_integral_negBinomialPMF_siteSuccessProb ν N
  rwa [probReal_univ] at h

/-- For every measure `ν` on `ℝ` and natural numbers `N` and `n`,
`nullLaw ν N {n} = ENNReal.ofReal (nullPMF ν N n)`.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
SI Appendix, Eq. (4). -/
theorem nullLaw_singleton (ν : Measure ℝ) (N n : ℕ) :
    nullLaw ν N {n} = ENNReal.ofReal (nullPMF ν N n) := by
  rw [nullLaw, Measure.sum_smul_dirac_singleton]

/-- For every measure `ν` on `ℝ` and natural numbers `N` and `n`,
`(nullLaw ν N).real {n} = nullPMF ν N n`.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
SI Appendix, Eq. (4). -/
theorem nullLaw_real_singleton (ν : Measure ℝ) (N n : ℕ) :
    (nullLaw ν N).real {n} = nullPMF ν N n := by
  rw [measureReal_def, nullLaw_singleton, ENNReal.toReal_ofReal (nullPMF_nonneg ν N n)]

/-- For a probability measure `ν` on `ℝ` and a natural number `N`, `nullLaw ν N` is a
probability measure.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
SI Appendix, Eq. (4). -/
instance isProbabilityMeasure_nullLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] (N : ℕ) :
    IsProbabilityMeasure (nullLaw ν N) := by
  constructor
  rw [nullLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [FunLike.coe_smul, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (nullPMF_nonneg ν N) (hasSum_nullPMF ν N).summable,
    (hasSum_nullPMF ν N).tsum_eq, ENNReal.ofReal_one]

/-- **No sites, no reads.** For a probability measure `ν` on `ℝ`, `nullLaw ν 0` is the point mass
at `0`.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
SI Appendix, Eq. (3) (derived for `N = 0`). -/
theorem nullLaw_zero_sites (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    nullLaw ν 0 = Measure.dirac 0 := by
  refine Measure.ext_iff_singleton.mpr fun n => ?_
  rw [nullLaw_singleton, nullPMF]
  simp_rw [Nat.cast_zero, negBinomialPMF_zero_left]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, Measure.dirac_apply' _ (measurableSet_singleton n), Ne.symm hn]

/-- **No fitness variation.** For a real `x₀` and natural numbers `N` and `n`,
`nullPMF (Measure.dirac x₀) N n = negBinomialPMF N (siteSuccessProb x₀) n`.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
SI Appendix, Eq. (3). -/
theorem nullPMF_dirac (x₀ : ℝ) (N n : ℕ) :
    nullPMF (Measure.dirac x₀) N n = negBinomialPMF N (siteSuccessProb x₀) n := by
  simp [nullPMF]

/-- **The cap is invisible above one.** For a measure `ν` on `ℝ` with `1 ≤ x` for `ν`-almost every
`x` and natural numbers `N` and `n`, `nullPMF ν N n = ∫ x, negBinomialPMF N x⁻¹ n ∂ν`, the
uncapped mixture of the source.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
SI Appendix, Eqs. (3)–(4). -/
theorem nullPMF_eq_of_ae_one_le {ν : Measure ℝ} (h : ∀ᵐ x ∂ν, 1 ≤ x) (N n : ℕ) :
    nullPMF ν N n = ∫ x, negBinomialPMF N x⁻¹ n ∂ν :=
  integral_congr_ae (h.mono fun x hx => by simp only [siteSuccessProb_of_one_le hx])

/-- **Null CDF.** For a probability measure `ν` on `ℝ` and natural numbers `N` and `n`, the lower
tail `lowerTail (nullLaw ν N) n` equals
`∫ x, ∑ k ∈ range (n + 1), negBinomialPMF N (siteSuccessProb x) k ∂ν`, the negative binomial CDF
at `n` averaged over `ν`.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
SI Appendix, Eq. (4). -/
theorem lowerTail_nullLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] (N n : ℕ) :
    lowerTail (nullLaw ν N) n =
      ∫ x, ∑ k ∈ range (n + 1), negBinomialPMF N (siteSuccessProb x) k ∂ν := by
  have hset : {j : ℕ | j ≤ n} = ↑(range (n + 1)) := by
    ext j
    simp
  unfold lowerTail
  rw [hset, ← sum_measureReal_singleton,
    integral_finsetSum _ fun k _ => integrable_negBinomialPMF_siteSuccessProb ν N k]
  simp_rw [nullLaw_real_singleton, nullPMF]

/-- **Null mass of zero reads.** For every measure `ν` on `ℝ` and natural number `N`,
`nullPMF ν N 0 = ∫ x, siteSuccessProb x ^ N ∂ν`.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
SI Appendix, Eq. (3). -/
theorem nullPMF_zero (ν : Measure ℝ) (N : ℕ) :
    nullPMF ν N 0 = ∫ x, siteSuccessProb x ^ N ∂ν := by
  simp [nullPMF, negBinomialPMF_natCast_zero]

/-- **Floor of every p-value.** For a probability measure `ν` on `ℝ` and natural numbers `N` and
`n`, `nullPMF ν N 0 ≤ lowerTail (nullLaw ν N) n`.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
Results, "FiTnEss" (detection power depends on the number of TA sites), derived. -/
theorem nullPMF_zero_le_lowerTail (ν : Measure ℝ) [IsProbabilityMeasure ν] (N n : ℕ) :
    nullPMF ν N 0 ≤ lowerTail (nullLaw ν N) n := by
  calc nullPMF ν N 0 = lowerTail (nullLaw ν N) 0 := by
        rw [lowerTail, ← nullLaw_real_singleton]
        congr 1
        ext j
        simp
    _ ≤ lowerTail (nullLaw ν N) n := lowerTail_mono _ (Nat.zero_le n)

private theorem integrable_siteSuccessProb_pow (ν : Measure ℝ) [IsFiniteMeasure ν] (N : ℕ) :
    Integrable (fun x => siteSuccessProb x ^ N) ν :=
  Integrable.of_bound (continuous_siteSuccessProb.pow N).aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (pow_nonneg (siteSuccessProb_pos x).le N)]
      exact pow_le_one₀ (siteSuccessProb_pos x).le (siteSuccessProb_le_one x))

/-- For a probability measure `ν` on `ℝ` and a natural number `N`, `0 < nullPMF ν N 0`.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
SI Appendix, Eq. (3), derived. -/
theorem nullPMF_zero_pos (ν : Measure ℝ) [IsProbabilityMeasure ν] (N : ℕ) :
    0 < nullPMF ν N 0 := by
  rw [nullPMF_zero]
  have hpos : ∀ x, 0 < siteSuccessProb x ^ N := fun x => pow_pos (siteSuccessProb_pos x) N
  rw [integral_pos_iff_support_of_nonneg (fun x => (hpos x).le)
    (integrable_siteSuccessProb_pow ν N)]
  have hsupp : Function.support (fun x => siteSuccessProb x ^ N) = Set.univ := by
    ext x
    simp [(hpos x).ne']
  rw [hsupp, measure_univ]
  exact one_pos

/-- **More sites, smaller floor.** For a probability measure `ν` on `ℝ`, the map
`N ↦ nullPMF ν N 0` is antitone.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
Results, "FiTnEss" (detection power depends on the number of TA sites), derived. -/
theorem antitone_nullPMF_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Antitone fun N => nullPMF ν N 0 := by
  intro M N hMN
  simp only [nullPMF_zero]
  exact integral_mono (integrable_siteSuccessProb_pow ν N) (integrable_siteSuccessProb_pow ν M)
    fun x => pow_le_pow_of_le_one (siteSuccessProb_pos x).le (siteSuccessProb_le_one x) hMN

/-! ### The hierarchical model -/

/-- **The FiTnEss hierarchical model of a gene.** On a measure space `(Ω, μ)`, an inverse fitness
`X : Ω → ℝ` and site counts `Y : Fin N → Ω → ℕ` follow the model with mixing law `ν` when they are
measurable and, for every measurable `A ⊆ ℝ` and every `d : Fin N → ℕ`,
`μ {ω | X ω ∈ A ∧ ∀ i, Y i ω = d i}` equals the `ENNReal.ofReal` of
`∫ x in A, ∏ i, (1 - siteSuccessProb x) ^ d i * siteSuccessProb x ∂ν`: the source's Eqs. (1)–(2)
with the mixing law `ν` in place of the lognormal law and the capped success probability.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
SI Appendix, Eqs. (1)–(2). -/
structure IsSiteCountModel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ν : Measure ℝ)
    {N : ℕ} (X : Ω → ℝ) (Y : Fin N → Ω → ℕ) : Prop where
  /-- The inverse fitness is measurable. -/
  measurable_inverseFitness : Measurable X
  /-- Each site count is measurable. -/
  measurable_siteCount : ∀ i, Measurable (Y i)
  /-- The joint law of the inverse fitness and the site counts. -/
  measure_eq : ∀ A : Set ℝ, MeasurableSet A → ∀ d : Fin N → ℕ,
    μ {ω | X ω ∈ A ∧ ∀ i, Y i ω = d i} =
      ENNReal.ofReal (∫ x in A, ∏ i, (1 - siteSuccessProb x) ^ d i * siteSuccessProb x ∂ν)

private theorem integrable_prod_geometric (ν : Measure ℝ) [IsFiniteMeasure ν] {N : ℕ}
    (d : Fin N → ℕ) :
    Integrable (fun x => ∏ i, (1 - siteSuccessProb x) ^ d i * siteSuccessProb x) ν := by
  have h0 : ∀ x i, 0 ≤ (1 - siteSuccessProb x) ^ d i * siteSuccessProb x := fun x i =>
    mul_nonneg (pow_nonneg (sub_nonneg.mpr (siteSuccessProb_le_one x)) _)
      (siteSuccessProb_pos x).le
  have h1 : ∀ x i, (1 - siteSuccessProb x) ^ d i * siteSuccessProb x ≤ 1 := fun x i =>
    calc (1 - siteSuccessProb x) ^ d i * siteSuccessProb x ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ (sub_nonneg.mpr (siteSuccessProb_le_one x))
            (by linarith [siteSuccessProb_pos x])) (siteSuccessProb_le_one x)
            (siteSuccessProb_pos x).le zero_le_one
      _ = 1 := one_mul 1
  refine Integrable.of_bound ?_ 1 (ae_of_all _ fun x => ?_)
  · exact (continuous_finsetProd _ fun i _ =>
      ((continuous_const.sub continuous_siteSuccessProb).pow _).mul
        continuous_siteSuccessProb).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => h0 x i)]
    exact Finset.prod_le_one₀ (fun i _ => h0 x i) fun i _ => h1 x i

/-- **Given the inverse fitness, the gene total is negative binomial.** Let `μ` be a measure on
`Ω`, `ν` a finite measure on `ℝ`, and `X : Ω → ℝ`, `Y : Fin N → Ω → ℕ` follow
`IsSiteCountModel μ ν X Y`. Then for every measurable `A ⊆ ℝ` and every `n : ℕ`,
`μ {ω | X ω ∈ A ∧ ∑ i, Y i ω = n}` equals the `ENNReal.ofReal` of
`∫ x in A, negBinomialPMF N (siteSuccessProb x) n ∂ν`.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
SI Appendix, Eq. (3). -/
theorem measure_inverseFitness_mem_sum_siteCount_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ν : Measure ℝ} [IsFiniteMeasure ν] {N : ℕ} {X : Ω → ℝ}
    {Y : Fin N → Ω → ℕ} (h : IsSiteCountModel μ ν X Y) {A : Set ℝ} (hA : MeasurableSet A)
    (n : ℕ) :
    μ {ω | X ω ∈ A ∧ ∑ i, Y i ω = n} =
      ENNReal.ofReal (∫ x in A, negBinomialPMF N (siteSuccessProb x) n ∂ν) := by
  set S : (Fin N → ℕ) → Set Ω := fun d => {ω | X ω ∈ A ∧ ∀ i, Y i ω = d i} with hS
  have hset : {ω | X ω ∈ A ∧ ∑ i, Y i ω = n} = ⋃ d ∈ Finset.Nat.antidiagonalTuple N n, S d := by
    ext ω
    simp only [Set.mem_iUnion, hS, Set.mem_ofPred_eq, exists_prop,
      Finset.Nat.mem_antidiagonalTuple]
    constructor
    · rintro ⟨hX, hω⟩
      exact ⟨fun i => Y i ω, hω, hX, fun i => rfl⟩
    · rintro ⟨d, hd, hX, hY⟩
      refine ⟨hX, ?_⟩
      rw [← hd]
      exact Finset.sum_congr rfl fun i _ => hY i
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Nat.antidiagonalTuple N n)) S := by
    intro d _ d' _ hdd'
    refine Set.disjoint_left.mpr fun ω h1 h2 => hdd' ?_
    funext i
    rw [← h1.2 i, h2.2 i]
  have hmeasS : ∀ d ∈ Finset.Nat.antidiagonalTuple N n, MeasurableSet (S d) := by
    intro d _
    have hSd : S d = X ⁻¹' A ∩ ⋂ i, Y i ⁻¹' {d i} := by
      ext ω
      simp [hS]
    rw [hSd]
    exact (h.measurable_inverseFitness hA).inter
      (MeasurableSet.iInter fun i => h.measurable_siteCount i (measurableSet_singleton _))
  rw [hset, measure_biUnion_finset hdisj hmeasS]
  simp_rw [hS, h.measure_eq A hA]
  rw [← ENNReal.ofReal_sum_of_nonneg fun d _ => setIntegral_nonneg hA fun x _ =>
      Finset.prod_nonneg fun i _ => mul_nonneg
        (pow_nonneg (sub_nonneg.mpr (siteSuccessProb_le_one x)) _) (siteSuccessProb_pos x).le,
    ← integral_finsetSum _ fun d _ => integrable_prod_geometric (ν.restrict A) d]
  simp_rw [sum_antidiagonalTuple_prod_geometric]

/-- **The gene total has the null law.** Let `μ` be a measure on `Ω`, `ν` a finite measure on `ℝ`,
and `X : Ω → ℝ`, `Y : Fin N → Ω → ℕ` follow `IsSiteCountModel μ ν X Y`. Then the gene total
`ω ↦ ∑ i, Y i ω` has law `nullLaw ν N` under `μ`.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
SI Appendix, Eqs. (1)–(4). -/
theorem hasLaw_sum_siteCount {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure ℝ}
    [IsFiniteMeasure ν] {N : ℕ} {X : Ω → ℝ} {Y : Fin N → Ω → ℕ}
    (h : IsSiteCountModel μ ν X Y) : HasLaw (fun ω => ∑ i, Y i ω) (nullLaw ν N) μ := by
  have hm : Measurable fun ω => ∑ i, Y i ω :=
    Finset.measurable_sum _ fun i _ => h.measurable_siteCount i
  refine ⟨hm.aemeasurable, Measure.ext_iff_singleton.mpr fun n => ?_⟩
  rw [Measure.map_apply hm (measurableSet_singleton n), nullLaw_singleton, nullPMF,
    ← Measure.restrict_univ (μ := ν),
    ← measure_inverseFitness_mem_sum_siteCount_eq h MeasurableSet.univ n]
  congr 1
  ext ω
  simp

/-- **The inverse fitness has the mixing law.** Let `μ` be a measure on `Ω`, `ν` a finite measure
on `ℝ`, and `X : Ω → ℝ`, `Y : Fin N → Ω → ℕ` follow `IsSiteCountModel μ ν X Y`. Then `X` has law
`ν` under `μ`.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
SI Appendix, Eq. (1). -/
theorem hasLaw_inverseFitness {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure ℝ}
    [IsFiniteMeasure ν] {N : ℕ} {X : Ω → ℝ} {Y : Fin N → Ω → ℕ}
    (h : IsSiteCountModel μ ν X Y) : HasLaw X ν μ := by
  refine ⟨h.measurable_inverseFitness.aemeasurable, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply h.measurable_inverseFitness hA]
  have hm : Measurable fun ω => ∑ i, Y i ω :=
    Finset.measurable_sum _ fun i _ => h.measurable_siteCount i
  have hset : X ⁻¹' A = ⋃ n : ℕ, {ω | X ω ∈ A ∧ ∑ i, Y i ω = n} := by
    ext ω
    simp
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ => {ω | X ω ∈ A ∧ ∑ i, Y i ω = n}) :=
    fun a b hab => Set.disjoint_left.mpr fun ω h1 h2 => hab (h1.2.symm.trans h2.2)
  have hmeas : ∀ n : ℕ, MeasurableSet {ω | X ω ∈ A ∧ ∑ i, Y i ω = n} := fun n =>
    (h.measurable_inverseFitness hA).inter (hm (measurableSet_singleton n))
  rw [hset, measure_iUnion hdisj hmeas]
  simp_rw [measure_inverseFitness_mem_sum_siteCount_eq h hA]
  have hsum := hasSum_integral_negBinomialPMF_siteSuccessProb (ν.restrict A) N
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => setIntegral_nonneg hA fun x _ =>
      negBinomialPMF_siteSuccessProb_nonneg N n x) hsum.summable, hsum.tsum_eq,
    measureReal_restrict_apply_univ, ofReal_measureReal]

/-! ### P-values and essential calls -/

/-- **Gene p-values.** For a mixing law `ν`, site numbers `N : Fin m → ℕ` and read totals
`n : Fin m → ℕ` of `m` genes, `genePValues ν N n g = lowerTail (nullLaw ν (N g)) (n g)`: the
null probability of at most `n g` reads for a gene with `N g` sites.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
SI Appendix, Eq. (7), with `≤` as in Materials and Methods. -/
def genePValues {m : ℕ} (ν : Measure ℝ) (N n : Fin m → ℕ) : Fin m → ℝ :=
  fun g => lowerTail (nullLaw ν (N g)) (n g)

/-- **Essential calls in both replicates.** For a rejection rule
`reject : ℝ → (Fin m → ℝ) → Finset (Fin m)`, a level `α`, mixing laws `ν₁` and `ν₂` fitted to
two replicates, site numbers `N` and read totals `n₁` and `n₂`,
`essentialCalls reject α ν₁ ν₂ N n₁ n₂` is the set of genes in both
`reject α (genePValues ν₁ N n₁)` and `reject α (genePValues ν₂ N n₂)`. The source takes
`α = 0.05` with `reject = holmRejections` (maximal stringency) or `reject = bhRejections` (high
stringency) and phrases the call as an adjusted p-value below `α`; the base rejection sets use
non-strict thresholds `≤`.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
Materials and Methods and SI Appendix, "Calling essential genes". -/
def essentialCalls {m : ℕ} (reject : ℝ → (Fin m → ℝ) → Finset (Fin m)) (α : ℝ)
    (ν₁ ν₂ : Measure ℝ) (N n₁ n₂ : Fin m → ℕ) : Finset (Fin m) :=
  reject α (genePValues ν₁ N n₁) ∩ reject α (genePValues ν₂ N n₂)

private theorem le_of_mem_holmRejections {m : ℕ} {α : ℝ} (hα : 0 ≤ α) {p : Fin m → ℝ}
    {g : Fin m} (hg : g ∈ holmRejections α p) : p g ≤ α := by
  have hmem : p g ≤ α / ((m : ℝ) - holmIndex α p + 1) := (Finset.mem_filter.mp hg).2
  have hle : (holmIndex α p : ℝ) ≤ m := by exact_mod_cast holmIndex_le α p
  exact hmem.trans (div_le_self hα (by linarith))

private theorem le_of_mem_bhRejections {m : ℕ} {q : ℝ} (hq : 0 ≤ q) {p : Fin m → ℝ}
    {g : Fin m} (hg : g ∈ bhRejections q p) : p g ≤ q := by
  have hmem : p g ≤ q * bhIndex q p / m := (Finset.mem_filter.mp hg).2
  have hm : (0 : ℝ) < m := by exact_mod_cast g.pos
  have hle : (bhIndex q p : ℝ) ≤ m := by exact_mod_cast bhIndex_le q p
  calc p g ≤ q * bhIndex q p / m := hmem
    _ ≤ q * m / m := by gcongr
    _ = q := by field_simp

/-- **Few sites, no Holm call.** For mixing laws `ν₁` (a probability measure) and `ν₂`, site
numbers `N`, read totals `n₁` and `n₂` of `m` genes, a level `α` with `0 ≤ α`, and a gene `g` with
`α < nullPMF ν₁ (N g) 0`, the gene `g` is not in `essentialCalls holmRejections α ν₁ ν₂ N n₁ n₂`.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
Results, "FiTnEss" (detection power depends on the number of TA sites), derived. -/
theorem notMem_essentialCalls_holmRejections {m : ℕ} (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁]
    (N n₁ n₂ : Fin m → ℕ) {α : ℝ} (hα : 0 ≤ α) {g : Fin m} (hg : α < nullPMF ν₁ (N g) 0) :
    g ∉ essentialCalls holmRejections α ν₁ ν₂ N n₁ n₂ := by
  intro hmem
  have h1 := le_of_mem_holmRejections hα (Finset.mem_inter.mp hmem).1
  exact absurd (hg.trans_le (nullPMF_zero_le_lowerTail ν₁ (N g) (n₁ g))) (not_lt.mpr h1)

/-- **Few sites, no Benjamini–Hochberg call.** For mixing laws `ν₁` (a probability measure) and
`ν₂`, site numbers `N`, read totals `n₁` and `n₂` of `m` genes, a level `α` with `0 ≤ α`, and a
gene `g` with `α < nullPMF ν₁ (N g) 0`, the gene `g` is not in
`essentialCalls bhRejections α ν₁ ν₂ N n₁ n₂`.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
Results, "FiTnEss" (detection power depends on the number of TA sites), derived. -/
theorem notMem_essentialCalls_bhRejections {m : ℕ} (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁]
    (N n₁ n₂ : Fin m → ℕ) {α : ℝ} (hα : 0 ≤ α) {g : Fin m} (hg : α < nullPMF ν₁ (N g) 0) :
    g ∉ essentialCalls bhRejections α ν₁ ν₂ N n₁ n₂ := by
  intro hmem
  have h1 := le_of_mem_bhRejections hα (Finset.mem_inter.mp hmem).1
  exact absurd (hg.trans_le (nullPMF_zero_le_lowerTail ν₁ (N g) (n₁ g))) (not_lt.mpr h1)

/-- **Family-wise error of the maximal-stringency calls.** Let `P` be a measure on `Ω`, `ν₁` a
probability measure and `ν₂` a measure on `ℝ`, `N` the site numbers and `n₁`, `n₂ : Fin m → Ω → ℕ`
the read totals of `m` genes in two replicates, and `H0` a set of genes whose first-replicate
totals have the null laws: `HasLaw (n₁ g) (nullLaw ν₁ (N g)) P` for `g ∈ H0`. Then for
`0 ≤ α ≤ 1`, the `P`-measure of the set of `ω` where
`essentialCalls holmRejections α ν₁ ν₂ N (fun g => n₁ g ω) (fun g => n₂ g ω)` meets `H0` is at
most `ENNReal.ofReal α`.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of
Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080,
SI Appendix, "Calling essential genes" (Holm–Bonferroni at `α = 0.05`), derived. -/
theorem measure_essentialCalls_holmRejections_inter_nonempty_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {m : ℕ} (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁] (N : Fin m → ℕ)
    (n₁ n₂ : Fin m → Ω → ℕ) (H0 : Finset (Fin m))
    (hnull : ∀ g ∈ H0, HasLaw (n₁ g) (nullLaw ν₁ (N g)) P) {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) :
    P {ω | (essentialCalls holmRejections α ν₁ ν₂ N (fun g => n₁ g ω) (fun g => n₂ g ω) ∩
      H0).Nonempty} ≤ ENNReal.ofReal α := by
  refine le_trans (measure_mono fun ω hω => ?_) (measure_holm_familywiseError_le P
    (fun g ω => lowerTailPValue (nullLaw ν₁ (N g)) (n₁ g) ω) H0
    (fun g hg => isValidPValue_lowerTailPValue (hnull g hg)) hα₀ hα₁)
  obtain ⟨g, hg⟩ := hω
  exact ⟨g, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hg).1).1,
    (Finset.mem_inter.mp hg).2⟩⟩

end

end

end Domains.Biology.Omics.TnSeqFitnessNull
