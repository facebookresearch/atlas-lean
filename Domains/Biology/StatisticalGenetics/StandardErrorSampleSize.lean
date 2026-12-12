/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Domains.Biology.StatisticalGenetics.PolygenicTransmission
public import MathlibExt.Probability.Statistics.MidpointMedian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Standard-error versus sample-size diagnostic for GWAS meta-analysis

Fixed-design regression moments, Hardy–Weinberg allele-count variance, and quantified
calibration bounds for the standard-error versus sample-size diagnostic.

Source: T. W. Winkler et al., "Quality control and conduct of genome-wide association
meta-analyses", Nature Protocols 9 (2014), 1192–1212, SE–N plot, Steps 19–20,
Equations (1)–(2) and Table 3, https://doi.org/10.1038/nprot.2014.071.
-/

@[expose] public section

namespace WantedExt.Biology.StandardErrorSampleSizeWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg
open Domains.Biology.StatisticalGenetics
open scoped InnerProductSpace

/-- `actual` is within relative tolerance `δ` of `reference`:
`(1 - δ) * reference ≤ actual ≤ (1 + δ) * reference` (used here with `reference > 0`). -/
def RelativeClose (δ actual reference : ℝ) : Prop :=
  (1 - δ) * reference ≤ actual ∧ actual ≤ (1 + δ) * reference

private theorem residual_coefficient {d : ℕ}
    (x r : EuclideanSpace ℝ (Fin d))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hr : r = x - V.starProjection x) (hrne : r ≠ 0)
    (Y fit : EuclideanSpace ℝ (Fin d)) (b : ℝ) (hfit : fit ∈ V)
    (hnormal : Y - fit - b • x ∈ (V ⊔ Submodule.span ℝ {x})ᗮ) :
    0 < ∑ i, (r i) ^ 2 ∧ b = (∑ i, r i * Y i) / (∑ i, (r i) ^ 2) := by
  classical
  have hrorth : r ∈ Vᗮ := hr ▸ V.sub_starProjection_mem_orthogonal x
  have hrr : inner ℝ r r = ∑ i, (r i) ^ 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, pow_two]
  have hqne : (∑ i, (r i) ^ 2) ≠ 0 := by
    intro hz
    exact hrne (inner_self_eq_zero.mp (hrr.trans hz))
  have hq : 0 < ∑ i, (r i) ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (r i)) (Ne.symm hqne)
  have hproj : inner ℝ r (V.starProjection x) = 0 := by
    rw [real_inner_comm]
    exact hrorth _ (V.starProjection_apply_mem x)
  have hrx : inner ℝ r x = ∑ i, (r i) ^ 2 := by
    have h := hrr
    nth_rw 2 [hr] at h
    rw [inner_sub_right, hproj, sub_zero] at h
    exact h
  have hrfit : inner ℝ r fit = 0 := by
    rw [real_inner_comm]
    exact hrorth _ hfit
  have hrmem : r ∈ V ⊔ Submodule.span ℝ {x} := by
    rw [hr]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
      (Submodule.mem_sup_left (V.starProjection_apply_mem x))
  have h := hnormal r hrmem
  rw [inner_sub_right, inner_sub_right, inner_smul_right, hrfit, hrx] at h
  have hry : inner ℝ r Y = ∑ i, r i * Y i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hry] at h
  exact ⟨hq, (eq_div_iff hqne).mpr (by linarith)⟩

private theorem regression_variance {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r signal : Fin d → ℝ)
    (ε : Ω → Fin d → ℝ) (b : Ω → ℝ) (v : ℝ)
    (hb : ∀ ω, b ω = (∑ i, r i * (signal i + ε ω i)) / (∑ i, (r i) ^ 2))
    (hL2 : ∀ i, MemLp (fun ω => ε ω i) 2 μ)
    (hcov : ∀ i l, covariance (fun ω => ε ω i) (fun ω => ε ω l) μ =
      if i = l then v else 0) :
    variance b μ = v / (∑ i, (r i) ^ 2) := by
  classical
  let q := ∑ i, (r i) ^ 2
  let Z := fun ω => ∑ i, r i * ε ω i
  have hZ : MemLp Z 2 μ := memLp_finsetSum _ fun i _ => (hL2 i).const_mul (r i)
  have hb' : b = fun ω => (∑ i, r i * signal i) / q + q⁻¹ * Z ω := by
    funext ω
    rw [hb ω]
    simp only [mul_add, Finset.sum_add_distrib, Z, div_eq_mul_inv]
    ring
  rw [hb', variance_const_add ((hZ.const_mul q⁻¹).aestronglyMeasurable),
    variance_const_mul, variance_fun_sum (fun i => (hL2 i).const_mul (r i))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, hcov,
    mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have he : (∑ i, r i * (r i * v)) = q * v := by
    simp only [q, Finset.sum_mul, pow_two]
    congr 1
    funext i
    ring
  rw [he]
  change q⁻¹ ^ 2 * (q * v) = v / q
  field_simp

private theorem offspring_variance (G : PMF (Bool × Bool)) :
    let p := min (gamete G true).toReal (gamete G false).toReal
    variance (fun g => (PolygenicTransmission.alleleCount g : ℝ)) (offspring G).toMeasure =
      2 * p * (1 - p) := by
  have hL2 : MemLp (fun g => (PolygenicTransmission.alleleCount g : ℝ)) 2
      (offspring G).toMeasure := by
    apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 2
    exact Filter.Eventually.of_forall fun ⟨a, b⟩ => by
      cases a <;> cases b <;> norm_num [PolygenicTransmission.alleleCount]
  rw [variance_eq_sub hL2, PMF.integral_eq_sum, PMF.integral_eq_sum]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, offspring_apply,
    ENNReal.toReal_mul, smul_eq_mul, Pi.pow_apply, PolygenicTransmission.alleleCount,
    Bool.toNat_true, Bool.toNat_false, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
  have hf := freq_true_add_freq_false G
  rcases le_total (gamete G true).toReal (gamete G false).toReal with h | h
  · rw [min_eq_left h]
    rw [show (gamete G false).toReal = 1 - (gamete G true).toReal by linarith]
    ring
  · rw [min_eq_right h]
    rw [show (gamete G true).toReal = 1 - (gamete G false).toReal by linarith]
    ring

private theorem relative_variance_bounds (a q n N g P δ : ℝ)
    (hq : 0 < q) (hN : 0 < N) (hg : 0 < g) (hP : 0 < P)
    (hδ : 0 ≤ δ) (hδlt : δ < 1)
    (ha : RelativeClose δ a P) (hr : RelativeClose δ q (n * g))
    (hn : RelativeClose δ n N) :
    (1 - δ) / (1 + δ) ^ 2 * (P / (N * g)) ≤ a / q ∧
      a / q ≤ (1 + δ) / (1 - δ) ^ 2 * (P / (N * g)) := by
  have hA : 0 < 1 - δ := by linarith
  have hB : 0 < 1 + δ := by linarith
  have hNg : 0 < N * g := mul_pos hN hg
  have hlow : (1 - δ) ^ 2 * (N * g) ≤ q := by
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hn.1 hg.le) hA.le
    nlinarith [hr.1]
  have hupp : q ≤ (1 + δ) ^ 2 * (N * g) := by
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hn.2 hg.le) hB.le
    nlinarith [hr.2]
  have hln : 0 ≤ (1 - δ) / (1 + δ) ^ 2 * (P / (N * g)) := by positivity
  have hun : 0 ≤ (1 + δ) / (1 - δ) ^ 2 * (P / (N * g)) := by positivity
  have hleq : (1 - δ) / (1 + δ) ^ 2 * (P / (N * g)) *
      ((1 + δ) ^ 2 * (N * g)) = (1 - δ) * P := by
    field_simp
  have hueq : (1 + δ) / (1 - δ) ^ 2 * (P / (N * g)) *
      ((1 - δ) ^ 2 * (N * g)) = (1 + δ) * P := by
    field_simp
  constructor
  · apply (le_div_iff₀ hq).mpr
    have h := mul_le_mul_of_nonneg_left hupp hln
    rw [hleq] at h
    exact h.trans ha.1
  · apply (div_le_iff₀ hq).mpr
    have h := mul_le_mul_of_nonneg_left hlow hun
    rw [hueq] at h
    exact ha.2.trans h

private theorem sorted_sample {m : ℕ} (f : Fin m → ℝ) :
    ((List.ofFn f : List ℝ) : Multiset ℝ).sort (· ≤ ·) =
      List.ofFn (fun i => f (Tuple.sort f i)) := by
  apply List.Perm.eq_of_pairwise'
    (((List.ofFn f : List ℝ) : Multiset ℝ).pairwise_sort _)
    ((Tuple.monotone_sort f).sortedLE_ofFn.pairwise)
  apply Multiset.coe_eq_coe.mp
  rw [Multiset.sort_eq]
  exact Multiset.coe_eq_coe.mpr ((Tuple.sort f).ofFn_comp_perm f).symm

private theorem sorted_sample_mono {m : ℕ} (f g : Fin m → ℝ)
    (hfg : ∀ i, f i ≤ g i) (j : Fin m) :
    f (Tuple.sort f j) ≤ g (Tuple.sort g j) := by
  classical
  have hcount (u : Fin m → ℝ) (a : ℝ) :
      (Finset.univ.filter (fun i => u (Tuple.sort u i) ≤ a)).card =
        (Finset.univ.filter (fun i => u i ≤ a)).card := by
    simp only [Finset.card_filter]
    exact Equiv.sum_comp (Tuple.sort u) (fun i => if u i ≤ a then 1 else 0)
  have hg := (Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort g)).mpr
    (le_refl (g (Tuple.sort g j)))
  change j.val < (Finset.univ.filter (fun i => g (Tuple.sort g i) ≤ g (Tuple.sort g j))).card at hg
  rw [hcount] at hg
  have hc : (Finset.univ.filter (fun i => g i ≤ g (Tuple.sort g j))).card ≤
      (Finset.univ.filter (fun i => f i ≤ g (Tuple.sort g j))).card := by
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (hfg i).trans hi
  apply (Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort f)).mp
  change j.val < (Finset.univ.filter (fun i => f (Tuple.sort f i) ≤ g (Tuple.sort g j))).card
  rw [hcount]
  exact hg.trans_le hc

private theorem sample_median_mono {m : ℕ} (hm : 0 < m) (f g : Fin m → ℝ)
    (hfg : ∀ i, f i ≤ g i) :
    Multiset.midpointMedian ((List.ofFn f : List ℝ) : Multiset ℝ) ≤
      Multiset.midpointMedian ((List.ofFn g : List ℝ) : Multiset ℝ) := by
  rw [Multiset.midpointMedian_eq_sorted, Multiset.midpointMedian_eq_sorted,
    sorted_sample, sorted_sample]
  simp only [List.length_ofFn]
  have hl : (m - 1) / 2 < m := by omega
  have hu : m / 2 < m := by omega
  simp only [List.getElem?_ofFn, dite_eq_left hl, dite_eq_left hu, Option.getD_some]
  exact div_le_div_of_nonneg_right
    (add_le_add (sorted_sample_mono f g hfg ⟨_, hl⟩)
      (sorted_sample_mono f g hfg ⟨_, hu⟩)) (by norm_num)

private theorem sample_median_scale {m : ℕ} (a : ℝ) (f : Fin m → ℝ) :
    Multiset.midpointMedian ((List.ofFn (fun i => a * f i) : List ℝ) : Multiset ℝ) =
      a * Multiset.midpointMedian ((List.ofFn f : List ℝ) : Multiset ℝ) := by
  simpa only [Multiset.map_coe, List.map_ofFn, Function.comp_def] using
    Multiset.midpointMedian_map_mul a ((List.ofFn f : List ℝ) : Multiset ℝ)

private theorem scaled_sqrt (L P N g : ℝ) (hL : 0 ≤ L) (hP : 0 < P)
    (hN : 0 < N) :
    Real.sqrt (L * (P / (N * g))) =
      (Real.sqrt L * Real.sqrt (P / N)) * (Real.sqrt g)⁻¹ := by
  rw [Real.sqrt_mul hL]
  have he : P / (N * g) = (P / N) / g := by ring
  rw [he, Real.sqrt_div (div_pos hP hN).le]
  ring

private theorem median_variance_bounds {m : ℕ} (hm : 0 < m)
    (se g : Fin m → ℝ) (N P c L U : ℝ)
    (hN : 0 < N) (hP : 0 < P) (hc : 0 < c) (hL : 0 < L) (hU : 0 < U)
    (hse : ∀ j, 0 ≤ se j)
    (hb : ∀ j, L * (P / (N * g j)) ≤ (se j) ^ 2 ∧ (se j) ^ 2 ≤ U * (P / (N * g j)))
    (hcal : Multiset.midpointMedian
      ((List.ofFn (fun j => (Real.sqrt (g j))⁻¹) : List ℝ) : Multiset ℝ) = c) :
    let med := Multiset.midpointMedian ((List.ofFn se : List ℝ) : Multiset ℝ)
    (Real.sqrt L * Real.sqrt (P / N) * c ≤ med ∧
      med ≤ Real.sqrt U * Real.sqrt (P / N) * c) ∧ 0 < med := by
  have hlo (j : Fin m) :
      (Real.sqrt L * Real.sqrt (P / N)) * (Real.sqrt (g j))⁻¹ ≤ se j := by
    have h := Real.sqrt_le_sqrt (hb j).1
    rwa [Real.sqrt_sq (hse j), scaled_sqrt L P N (g j) hL.le hP hN] at h
  have hup (j : Fin m) :
      se j ≤ (Real.sqrt U * Real.sqrt (P / N)) * (Real.sqrt (g j))⁻¹ := by
    have h := Real.sqrt_le_sqrt (hb j).2
    rwa [Real.sqrt_sq (hse j), scaled_sqrt U P N (g j) hU.le hP hN] at h
  have hl := sample_median_mono hm _ se hlo
  have hu := sample_median_mono hm se _ hup
  rw [sample_median_scale, hcal] at hl hu
  exact ⟨⟨hl, hu⟩, (mul_pos (mul_pos (Real.sqrt_pos.mpr hL)
    (Real.sqrt_pos.mpr (div_pos hP hN))) hc).trans_le hl⟩

private theorem median_line_bounds (med N P c L U : ℝ)
    (hm : 0 < med) (hN : 0 < N) (hP : 0 < P) (hc : 0 < c)
    (hL : 0 < L) (hU : 0 < U)
    (hmed : Real.sqrt L * Real.sqrt (P / N) * c ≤ med ∧
      med ≤ Real.sqrt U * Real.sqrt (P / N) * c) :
    (Real.sqrt N / Real.sqrt U ≤ c * Real.sqrt P / med ∧
      c * Real.sqrt P / med ≤ Real.sqrt N / Real.sqrt L) ∧
    ((c * Real.sqrt P)⁻¹ * Real.sqrt N / Real.sqrt U ≤ med⁻¹ ∧
      med⁻¹ ≤ (c * Real.sqrt P)⁻¹ * Real.sqrt N / Real.sqrt L) := by
  have hz : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have ht : 0 < c * Real.sqrt P := mul_pos hc (Real.sqrt_pos.mpr hP)
  have ha : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hb : 0 < Real.sqrt U := Real.sqrt_pos.mpr hU
  have hl : Real.sqrt L * (c * Real.sqrt P) ≤ med * Real.sqrt N := by
    apply (div_le_iff₀ hz).mp
    convert hmed.1 using 1
    rw [Real.sqrt_div hP.le]
    ring
  have hu : med * Real.sqrt N ≤ Real.sqrt U * (c * Real.sqrt P) := by
    apply (le_div_iff₀ hz).mp
    convert hmed.2 using 1
    rw [Real.sqrt_div hP.le]
    ring
  have hnorm : Real.sqrt N / Real.sqrt U ≤ c * Real.sqrt P / med ∧
      c * Real.sqrt P / med ≤ Real.sqrt N / Real.sqrt L := by
    constructor
    · apply (div_le_div_iff₀ hb hm).mpr
      nlinarith [hu]
    · apply (div_le_div_iff₀ hm ha).mpr
      nlinarith [hl]
  have hid (a : ℝ) : (c * Real.sqrt P)⁻¹ * Real.sqrt N / a =
      Real.sqrt N / ((c * Real.sqrt P) * a) := by ring
  refine ⟨hnorm, ?_, ?_⟩
  · rw [hid, ← one_div]
    apply (div_le_div_iff₀ (mul_pos ht hb) hm).mpr
    nlinarith [hu]
  · rw [hid, ← one_div]
    apply (div_le_div_iff₀ hm (mul_pos ht ha)).mpr
    nlinarith [hl]

/-- **The SE–N diagnostic for quantitative-trait GWAS meta-analysis.**
For fixed designs, the least-squares normal equations and nonzero residualized genotype give
`SE² = var(β̂) = errorVariance / ∑ᵢ residualᵢ²`. Errors are square-integrable, uncorrelated and
homoscedastic; Gaussianity is unnecessary. The intercept belongs to the adjustment subspace.
The numerator is regression error variance and may be zero, including for an exact fit.

Here the three informal approximations are quantified by a common `0 ≤ δ < 1`:
error variance is relatively close to phenotype variance, residual genotype sum of squares to
variant sample size times genotype variance, and variant sample size to the study maximum.
`phenotypeVariance > 0` is shared across studies using the same phenotype transformation and
least-squares analysis; with covariates it denotes the covariate-adjusted phenotype variance.
The resulting multiplicative variance bounds are `L = (1-δ)/(1+δ)²` and
`U = (1+δ)/(1-δ)²`. Positive-scaling equivariance and monotonicity of the midpoint median give
the median-SE bounds, the normalized equation (1), and the inverse-median-SE line bounds.
Medians are `Multiset.midpointMedian` of the samples, and the allele count is
`PolygenicTransmission.alleleCount`, read as a real number.
At `δ = 0` these are exact equalities, with origin-passing slope
`1 / (c * sqrt phenotypeVariance)`.

The Hardy–Weinberg refinement uses `offspring` and its product law `offspring_apply`:
unimputed allele-count variance is `2*p*(1-p)`, with `p` the smaller allele frequency,
giving equation (2) whenever the supplied genotype variances are those offspring variances.
No nonlinear commutation with the median is assumed. Positive genotype variances exclude
monomorphic variants in this refinement.

`c > 0` is a supplied reference for platform, imputation panel and ancestry; each study's
median inverse genotype standard deviation must agree with it for calibration. An off-band
point implies failure of calibration or at least one quantified approximation, conditional on
the fixed-design moment model.

Source: T. W. Winkler et al., "Quality control and conduct of genome-wide association
meta-analyses", Nature Protocols 9 (2014), 1192–1212, SE–N plot, Steps 19–20,
Equations (1)–(2) and Table 3, https://doi.org/10.1038/nprot.2014.071. -/
public theorem standardError_sampleSize_diagnostic
    (s m : ℕ) (hm : 0 < m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : Fin s → ℕ) (n : Fin s → Fin m → ℕ)
    (hN : ∀ k, 0 < N k) (hn : ∀ k j, 0 < n k j)
    (hmaximum : ∀ k j, n k j ≤ N k)
    (hattained : ∀ k, ∃ j, n k j = N k)
    (x r : (k : Fin s) → (j : Fin m) → EuclideanSpace ℝ (Fin (n k j)))
    (V : (k : Fin s) → (j : Fin m) →
      Submodule ℝ (EuclideanSpace ℝ (Fin (n k j))))
    (hintercept : ∀ k j, WithLp.toLp 2 (fun _ : Fin (n k j) => (1 : ℝ)) ∈ V k j)
    (hresidual : ∀ k j, r k j = x k j - (V k j).starProjection (x k j))
    (hidentifiable : ∀ k j, r k j ≠ 0)
    (signal : (k : Fin s) → (j : Fin m) → EuclideanSpace ℝ (Fin (n k j)))
    (ε Y fit : (k : Fin s) → (j : Fin m) → Ω → EuclideanSpace ℝ (Fin (n k j)))
    (βhat : Fin s → Fin m → Ω → ℝ)
    (hmodel : ∀ k j ω, Y k j ω = signal k j + ε k j ω)
    (hfit : ∀ k j ω, fit k j ω ∈ V k j)
    (hnormal : ∀ k j ω, Y k j ω - fit k j ω - βhat k j ω • x k j ∈
      (V k j ⊔ Submodule.span ℝ {x k j})ᗮ)
    (errorVariance genotypeVariance : Fin s → Fin m → ℝ)
    (hL2 : ∀ k j i, MemLp (fun ω => ε k j ω i) 2 μ)
    (hcov : ∀ k j i l,
      covariance (fun ω => ε k j ω i) (fun ω => ε k j ω l) μ =
        if i = l then errorVariance k j else 0)
    (hgenotype : ∀ k j, 0 < genotypeVariance k j)
    (phenotypeVariance c δ : ℝ)
    (hphenotype : 0 < phenotypeVariance) (hc : 0 < c)
    (hδ : 0 ≤ δ) (hδlt : δ < 1) :
    let q := fun k j => ∑ i : Fin (n k j), (r k j i) ^ 2
    let se := fun k j => Real.sqrt (variance (βhat k j) μ)
    let medianSE := fun k => Multiset.midpointMedian ((List.ofFn (se k) : List ℝ) : Multiset ℝ)
    let studyC := fun k => Multiset.midpointMedian
      ((List.ofFn (fun j => (Real.sqrt (genotypeVariance k j))⁻¹) : List ℝ) : Multiset ℝ)
    let L := (1 - δ) / (1 + δ) ^ 2
    let U := (1 + δ) / (1 - δ) ^ 2
    (∀ k j,
      (∀ ω, βhat k j ω = (∑ i : Fin (n k j), r k j i * Y k j ω i) / q k j) ∧
      (se k j) ^ 2 = variance (βhat k j) μ ∧
      variance (βhat k j) μ = errorVariance k j / q k j) ∧
    (∀ G : PMF (Bool × Bool),
      let p := min (gamete G true).toReal (gamete G false).toReal
      variance (fun g => (PolygenicTransmission.alleleCount g : ℝ)) (offspring G).toMeasure =
        2 * p * (1 - p)) ∧
    (∀ k (G : Fin m → PMF (Bool × Bool)),
      (∀ j, genotypeVariance k j =
        variance (fun g => (PolygenicTransmission.alleleCount g : ℝ)) (offspring (G j)).toMeasure) →
      let p := fun j => min (gamete (G j) true).toReal (gamete (G j) false).toReal
      studyC k = Multiset.midpointMedian
        ((List.ofFn (fun j => (Real.sqrt (2 * p j * (1 - p j)))⁻¹) : List ℝ) : Multiset ℝ)) ∧
    ∀ k,
      let calibrated := studyC k = c ∧ ∀ j,
        RelativeClose δ (errorVariance k j) phenotypeVariance ∧
        RelativeClose δ (q k j) ((n k j : ℝ) * genotypeVariance k j) ∧
        RelativeClose δ (n k j : ℝ) (N k : ℝ)
      let onBand :=
        (c * Real.sqrt phenotypeVariance)⁻¹ * Real.sqrt (N k) / Real.sqrt U ≤
          (medianSE k)⁻¹ ∧
        (medianSE k)⁻¹ ≤
          (c * Real.sqrt phenotypeVariance)⁻¹ * Real.sqrt (N k) / Real.sqrt L
      (calibrated →
        (∀ j, L * (phenotypeVariance / ((N k : ℝ) * genotypeVariance k j)) ≤
            (se k j) ^ 2 ∧
          (se k j) ^ 2 ≤ U * (phenotypeVariance / ((N k : ℝ) * genotypeVariance k j))) ∧
        (Real.sqrt L * Real.sqrt (phenotypeVariance / N k) * c ≤ medianSE k ∧
          medianSE k ≤ Real.sqrt U * Real.sqrt (phenotypeVariance / N k) * c) ∧
        (Real.sqrt (N k) / Real.sqrt U ≤ c * Real.sqrt phenotypeVariance / medianSE k ∧
          c * Real.sqrt phenotypeVariance / medianSE k ≤ Real.sqrt (N k) / Real.sqrt L) ∧
        onBand ∧
        (δ = 0 →
          medianSE k = Real.sqrt (phenotypeVariance / N k) * c ∧
          c * Real.sqrt phenotypeVariance / medianSE k = Real.sqrt (N k) ∧
          (medianSE k)⁻¹ = (c * Real.sqrt phenotypeVariance)⁻¹ * Real.sqrt (N k))) ∧
      (¬ onBand → studyC k ≠ c ∨ ∃ j,
        ¬ RelativeClose δ (errorVariance k j) phenotypeVariance ∨
        ¬ RelativeClose δ (q k j) ((n k j : ℝ) * genotypeVariance k j) ∨
        ¬ RelativeClose δ (n k j : ℝ) (N k : ℝ))
    := by
  classical
  let q := fun k j => ∑ i : Fin (n k j), (r k j i) ^ 2
  let se := fun k j => Real.sqrt (variance (βhat k j) μ)
  let medianSE := fun k => Multiset.midpointMedian ((List.ofFn (se k) : List ℝ) : Multiset ℝ)
  let studyC := fun k => Multiset.midpointMedian
    ((List.ofFn (fun j => (Real.sqrt (genotypeVariance k j))⁻¹) : List ℝ) : Multiset ℝ)
  let L := (1 - δ) / (1 + δ) ^ 2
  let U := (1 + δ) / (1 - δ) ^ 2
  have hq (k : Fin s) (j : Fin m) : 0 < q k j :=
    (residual_coefficient (x k j) (r k j) (V k j) (hresidual k j)
      (hidentifiable k j)
      (WithLp.toLp 2 (fun _ => (1 : ℝ))) (WithLp.toLp 2 (fun _ => (1 : ℝ)))
      0 (hintercept k j) (by simp)).1
  have hcoef (k : Fin s) (j : Fin m) (ω : Ω) :
      βhat k j ω = (∑ i, r k j i * Y k j ω i) / q k j :=
    (residual_coefficient (x k j) (r k j) (V k j) (hresidual k j)
      (hidentifiable k j) (Y k j ω) (fit k j ω) (βhat k j ω)
      (hfit k j ω) (hnormal k j ω)).2
  have hv (k : Fin s) (j : Fin m) :
      variance (βhat k j) μ = errorVariance k j / q k j := by
    apply regression_variance μ (fun i => r k j i) (fun i => signal k j i)
      (fun ω i => ε k j ω i) (βhat k j) (errorVariance k j)
    · intro ω
      rw [hcoef k j ω]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [hmodel k j ω]
      rfl
    · exact hL2 k j
    · exact hcov k j
  have hse (k : Fin s) (j : Fin m) : (se k j) ^ 2 = variance (βhat k j) μ :=
    Real.sq_sqrt (variance_nonneg _ _)
  have hL : 0 < L := by
    dsimp [L]
    exact div_pos (by linarith) (sq_pos_of_pos (by linarith))
  have hU : 0 < U := by
    dsimp [U]
    exact div_pos (by linarith) (sq_pos_of_pos (by linarith))
  refine ⟨fun k j => ⟨hcoef k j, hse k j, hv k j⟩, offspring_variance, ?_, ?_⟩
  · intro k G hG
    dsimp only [studyC]
    simp only [hG, offspring_variance]
  · intro k
    let calibrated := studyC k = c ∧ ∀ j,
      RelativeClose δ (errorVariance k j) phenotypeVariance ∧
      RelativeClose δ (q k j) ((n k j : ℝ) * genotypeVariance k j) ∧
      RelativeClose δ (n k j : ℝ) (N k : ℝ)
    let onBand :=
      (c * Real.sqrt phenotypeVariance)⁻¹ * Real.sqrt (N k) / Real.sqrt U ≤
        (medianSE k)⁻¹ ∧
      (medianSE k)⁻¹ ≤
        (c * Real.sqrt phenotypeVariance)⁻¹ * Real.sqrt (N k) / Real.sqrt L
    have hgood : calibrated → (∀ j, L * (phenotypeVariance / ((N k : ℝ) * genotypeVariance k j)) ≤
            (se k j) ^ 2 ∧
          (se k j) ^ 2 ≤ U * (phenotypeVariance / ((N k : ℝ) * genotypeVariance k j))) ∧
        (Real.sqrt L * Real.sqrt (phenotypeVariance / N k) * c ≤ medianSE k ∧
          medianSE k ≤ Real.sqrt U * Real.sqrt (phenotypeVariance / N k) * c) ∧
        (Real.sqrt (N k) / Real.sqrt U ≤ c * Real.sqrt phenotypeVariance / medianSE k ∧
          c * Real.sqrt phenotypeVariance / medianSE k ≤ Real.sqrt (N k) / Real.sqrt L) ∧
        onBand ∧
        (δ = 0 →
          medianSE k = Real.sqrt (phenotypeVariance / N k) * c ∧
          c * Real.sqrt phenotypeVariance / medianSE k = Real.sqrt (N k) ∧
          (medianSE k)⁻¹ = (c * Real.sqrt phenotypeVariance)⁻¹ * Real.sqrt (N k)) := by
      intro hcal
      have hNk : 0 < (N k : ℝ) := by
        obtain ⟨j, _⟩ := hattained k
        exact_mod_cast lt_of_lt_of_le (hn k j) (hmaximum k j)
      have hb (j : Fin m) : L * (phenotypeVariance / ((N k : ℝ) * genotypeVariance k j)) ≤
          (se k j) ^ 2 ∧ (se k j) ^ 2 ≤
          U * (phenotypeVariance / ((N k : ℝ) * genotypeVariance k j)) := by
        rw [hse k j, hv k j]
        exact relative_variance_bounds _ _ _ _ _ _ _ (hq k j) hNk (hgenotype k j)
          hphenotype hδ hδlt (hcal.2 j).1 (hcal.2 j).2.1 (hcal.2 j).2.2
      have hmed := median_variance_bounds hm (se k) (genotypeVariance k)
        (N k) phenotypeVariance c L U (by exact_mod_cast hN k) hphenotype hc hL hU
        (fun j => Real.sqrt_nonneg _) hb hcal.1
      have hline := median_line_bounds (medianSE k) (N k) phenotypeVariance c L U
        hmed.2 hNk hphenotype hc hL hU hmed.1
      refine ⟨hb, hmed.1, hline.1, hline.2, ?_⟩
      intro hd
      have heL : L = 1 := by simp [L, hd]
      have heU : U = 1 := by simp [U, hd]
      refine ⟨le_antisymm (by simpa [heU] using hmed.1.2)
        (by simpa [heL] using hmed.1.1),
        le_antisymm (by simpa [heL] using hline.1.2)
          (by simpa [heU] using hline.1.1),
        le_antisymm (by simpa [heL] using hline.2.2)
          (by simpa [heU] using hline.2.1)⟩
    refine ⟨hgood, ?_⟩
    intro hoff
    by_contra h
    push Not at h
    exact hoff (hgood h).2.2.2.1

end WantedExt.Biology.StandardErrorSampleSizeWanted
