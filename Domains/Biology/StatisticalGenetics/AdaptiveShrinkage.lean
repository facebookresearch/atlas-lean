/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import MathlibExt.Probability.Statistics.Bayesian.FinitePosterior

/-!
# Adaptive shrinkage with a unimodal Gaussian-mixture prior

This module defines the mixture simplex, prior, integrated likelihood, posterior, and posterior
weights for the adaptive shrinkage model. It proves the estimate laws, likelihood concavity,
optimizer existence, posterior mixture formula, and almost-everywhere conditional laws.

Source: M. Stephens, "False discovery rates: a new deal", Biostatistics 18 (2017), 275–294,
`https://doi.org/10.1093/biostatistics/kxw041`, Section 2, Equations (2.1)–(2.8). The positivity
of the likelihood and the existence of its maximizer on the simplex, the posterior weights, means
and variances, and the two properties of the penalized maximizer are derived here; Section 2
describes its penalty only in words.
-/

@[expose] public section

namespace WantedExt.Biology.AdaptiveShrinkageWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The mixture proportions, including the null component, as a subset of a real vector space. -/
def simplex (K : ℕ) : Set (Fin (K + 1) → ℝ) :=
  Set.range (fun p : Convexity.StdSimplex ℝ (Fin (K + 1)) => (p.weights : Fin (K + 1) → ℝ))

/-- The prior g(·; σ, π) = ∑_{k=0}^{K} π_k N(0, σ_k²) on ℝ, a π-weighted mixture of centred normal
laws (weights read as max(π_k, 0)); a component with σ_k = 0 is the point mass at 0. -/
noncomputable def prior (K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (π : Fin (K + 1) → ℝ) : Measure ℝ :=
  ∑ k, ENNReal.ofReal (π k) • gaussianReal 0 (σ k ^ 2)

/-- The likelihood is obtained by integrating the conditional density against the joint prior. -/
noncomputable def likelihood (J K : ℕ) (σ : Fin (K + 1) → ℝ≥0) (s : Fin J → ℝ≥0)
    (x : Fin J → ℝ) (π : Fin (K + 1) → ℝ) : ℝ :=
  ∫ b : Fin J → ℝ, ∏ j, gaussianPDFReal (b j) (s j ^ 2) (x j)
    ∂Measure.pi (fun _ : Fin J => prior K σ π)

/-- Bayes' posterior, defined by reweighting the prior with the observation density. -/
noncomputable def posterior (K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (π : Fin (K + 1) → ℝ) (s : ℝ≥0) (x : ℝ) : Measure ℝ :=
  (∫⁻ b, gaussianPDF b (s ^ 2) x ∂prior K σ π)⁻¹ •
    (prior K σ π).withDensity (fun b => gaussianPDF b (s ^ 2) x)

/-- The posterior probabilities of the Gaussian components, including the null component. -/
noncomputable def posteriorWeights (K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (π : Fin (K + 1) → ℝ) (s : ℝ≥0) (x : ℝ) : Fin (K + 1) → ℝ :=
  fun k => π k * gaussianPDFReal 0 (σ k ^ 2 + s ^ 2) x /
    ∑ l, π l * gaussianPDFReal 0 (σ l ^ 2 + s ^ 2) x

private theorem mem_simplex_iff (K : ℕ) (π : Fin (K + 1) → ℝ) :
    π ∈ simplex K ↔ (∀ k, 0 ≤ π k) ∧ ∑ k, π k = 1 := by
  simp only [simplex, Convexity.StdSimplex.range_toFun_comp_weights,
    Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]

private theorem convex_simplex (K : ℕ) : Convex ℝ (simplex K) := by
  intro π hπ ρ hρ a b ha hb hab
  obtain ⟨hπ₀, hπ₁⟩ := (mem_simplex_iff K π).mp hπ
  obtain ⟨hρ₀, hρ₁⟩ := (mem_simplex_iff K ρ).mp hρ
  apply (mem_simplex_iff K _).mpr
  constructor
  · intro k
    exact add_nonneg (mul_nonneg ha (hπ₀ k)) (mul_nonneg hb (hρ₀ k))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hπ₁, hρ₁, mul_one, hab]

private theorem compact_simplex (K : ℕ) : IsCompact (simplex K) := by
  exact isCompact_range (continuous_pi fun k =>
    Convexity.StdSimplex.continuous_weights_apply ℝ k)

private theorem null_vertex_mem_simplex (K : ℕ) :
    (fun k : Fin (K + 1) => if k = 0 then (1 : ℝ) else 0) ∈ simplex K := by
  refine ⟨Convexity.StdSimplex.single 0, ?_⟩
  funext k
  simp only [Convexity.StdSimplex.weights_single, Finsupp.single_apply, eq_comm]

private theorem mixture_density_pos (K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (π : Fin (K + 1) → ℝ) (hπ : π ∈ simplex K) (s : ℝ≥0) (hs : 0 < s) (x : ℝ) :
    0 < ∑ k, π k * gaussianPDFReal 0 (σ k ^ 2 + s ^ 2) x := by
  obtain ⟨hπ₀, hπ₁⟩ := (mem_simplex_iff K π).mp hπ
  have hsum : 0 < ∑ k, π k := by rw [hπ₁]; exact zero_lt_one
  obtain ⟨k, _, hk⟩ := (Finset.sum_pos_iff_of_nonneg (fun k _ => hπ₀ k)).mp hsum
  apply Finset.sum_pos' (fun k _ => mul_nonneg (hπ₀ k) (gaussianPDFReal_nonneg _ _ _))
  exact ⟨k, Finset.mem_univ k, mul_pos hk (gaussianPDFReal_pos _ _ _ (by positivity))⟩

private theorem posteriorWeights_mem_simplex (K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (π : Fin (K + 1) → ℝ) (hπ : π ∈ simplex K) (s : ℝ≥0) (hs : 0 < s) (x : ℝ) :
    posteriorWeights K σ π s x ∈ simplex K := by
  obtain ⟨hπ₀, _⟩ := (mem_simplex_iff K π).mp hπ
  have hpos := mixture_density_pos K σ π hπ s hs x
  apply (mem_simplex_iff K _).mpr
  constructor
  · intro k
    exact MathlibExt.Probability.Statistics.Bayesian.finitePosterior_nonneg hπ₀
      (fun k => gaussianPDFReal_nonneg 0 (σ k ^ 2 + s ^ 2) x) k
  · exact MathlibExt.Probability.Statistics.Bayesian.sum_finitePosterior hpos.ne'

private theorem prior_split (K : ℕ) (σ : Fin (K + 1) → ℝ≥0) (hσ₀ : σ 0 = 0)
    (π : Fin (K + 1) → ℝ) :
    prior K σ π = ENNReal.ofReal (π 0) • Measure.dirac 0 +
      ∑ k : Fin K, ENNReal.ofReal (π k.succ) • gaussianReal 0 (σ k.succ ^ 2) := by
  rw [prior, Fin.sum_univ_succ, hσ₀, zero_pow (by decide), gaussianReal_zero_var]

private theorem gaussian_density_product (a v : ℝ≥0) (ha : 0 < a) (hv : 0 < v)
    (x b : ℝ) :
    gaussianPDFReal 0 a b * gaussianPDFReal b v x =
      gaussianPDFReal 0 (a + v) x * gaussianPDFReal (a / (a + v) * x) (a * v / (a + v)) b := by
  have ha' : 0 < (a : ℝ) := ha
  have hv' : 0 < (v : ℝ) := hv
  have hav : (a : ℝ) + v ≠ 0 := ne_of_gt (add_pos ha' hv')
  have hexp : -(b - 0) ^ 2 / (2 * (a : ℝ)) + -(x - b) ^ 2 / (2 * (v : ℝ)) =
      -(x - 0) ^ 2 / (2 * ((a : ℝ) + v)) +
        -(b - (a : ℝ) / ((a : ℝ) + v) * x) ^ 2 /
          (2 * ((a : ℝ) * v / ((a : ℝ) + v))) := by
    field_simp
    ring
  have hroot : Real.sqrt (2 * Real.pi * (a : ℝ)) * Real.sqrt (2 * Real.pi * (v : ℝ)) =
      Real.sqrt (2 * Real.pi * ((a : ℝ) + v)) *
        Real.sqrt (2 * Real.pi * ((a : ℝ) * v / ((a : ℝ) + v))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  simp only [gaussianPDFReal, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div]
  rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_inv, hexp, hroot,
    mul_mul_mul_comm, ← Real.exp_add, ← mul_inv]

private theorem gaussian_reweight (a v : ℝ≥0) (hv : 0 < v) (x : ℝ) :
    (gaussianReal 0 a).withDensity (fun b => gaussianPDF b v x) =
      gaussianPDF 0 (a + v) x • gaussianReal (a / (a + v) * x) (a * v / (a + v)) := by
  by_cases ha : a = 0
  · simp [ha, dirac_withDensity]
  · have ha' : 0 < a := pos_iff_ne_zero.mpr ha
    have hv' : a * v / (a + v) ≠ 0 := by positivity
    rw [gaussianReal_of_var_ne_zero _ ha, gaussianReal_of_var_ne_zero _ hv',
      ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop),
      ← withDensity_smul _ (measurable_gaussianPDF _ _)]
    congr 1
    ext b
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, gaussianPDF,
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    exact congrArg ENNReal.ofReal (gaussian_density_product a v ha' hv x b)

private theorem sampling_lintegral (a v : ℝ≥0) (hv : 0 < v) (x : ℝ) :
    (∫⁻ b, gaussianPDF b v x ∂gaussianReal 0 a) = gaussianPDF 0 (a + v) x := by
  have h := congrArg (fun μ : Measure ℝ => μ Set.univ) (gaussian_reweight a v hv x)
  simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_apply, measure_univ, smul_eq_mul, mul_one] using h

private theorem sampling_integrable (a v : ℝ≥0) (hv : 0 < v) (x : ℝ) :
    Integrable (fun b => gaussianPDFReal b v x) (gaussianReal 0 a) := by
  refine ⟨by fun_prop, ?_⟩
  simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal (gaussianPDFReal_nonneg _ _ _)]
  change (∫⁻ b, gaussianPDF b v x ∂gaussianReal 0 a) < ∞
  rw [sampling_lintegral a v hv x]
  exact gaussianPDF_lt_top

private theorem sampling_integral (a v : ℝ≥0) (hv : 0 < v) (x : ℝ) :
    (∫ b, gaussianPDFReal b v x ∂gaussianReal 0 a) = gaussianPDFReal 0 (a + v) x := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun b => gaussianPDFReal_nonneg _ _ _)
    (by fun_prop)]
  change (∫⁻ b, gaussianPDF b v x ∂gaussianReal 0 a).toReal = _
  rw [sampling_lintegral a v hv x, toReal_gaussianPDF]

private theorem prior_integrable (K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (π : Fin (K + 1) → ℝ) (s : ℝ≥0) (hs : 0 < s) (x : ℝ) :
    Integrable (fun b => gaussianPDFReal b (s ^ 2) x) (prior K σ π) := by
  apply integrable_finsetSum_measure.mpr
  intro k _
  exact (sampling_integrable (σ k ^ 2) (s ^ 2) (by positivity) x).smul_measure ENNReal.ofReal_ne_top

private theorem prior_integral (K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (π : Fin (K + 1) → ℝ) (hπ : π ∈ simplex K) (s : ℝ≥0) (hs : 0 < s) (x : ℝ) :
    (∫ b, gaussianPDFReal b (s ^ 2) x ∂prior K σ π) =
      ∑ k, π k * gaussianPDFReal 0 (σ k ^ 2 + s ^ 2) x := by
  rw [prior, integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro k _
    rw [integral_smul_measure, ENNReal.toReal_ofReal (((mem_simplex_iff K π).mp hπ).1 k),
      sampling_integral _ _ (by positivity) x, smul_eq_mul]
  · intro k _
    exact (sampling_integrable (σ k ^ 2) (s ^ 2) (by positivity) x).smul_measure
      ENNReal.ofReal_ne_top

private theorem prior_probability (K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (π : Fin (K + 1) → ℝ) (hπ : π ∈ simplex K) : IsProbabilityMeasure (prior K σ π) := by
  constructor
  simp only [prior, sum_apply, smul_apply, measure_univ, smul_eq_mul,
    mul_one, ← ENNReal.ofReal_sum_of_nonneg (fun k _ => ((mem_simplex_iff K π).mp hπ).1 k),
    ((mem_simplex_iff K π).mp hπ).2, ENNReal.ofReal_one]

private theorem prior_sampling_lintegral (K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (π : Fin (K + 1) → ℝ) (hπ : π ∈ simplex K) (s : ℝ≥0) (hs : 0 < s) (x : ℝ) :
    (∫⁻ b, gaussianPDF b (s ^ 2) x ∂prior K σ π) =
      ENNReal.ofReal (∑ k, π k * gaussianPDFReal 0 (σ k ^ 2 + s ^ 2) x) := by
  rw [← prior_integral K σ π hπ s hs x,
    ofReal_integral_eq_lintegral_ofReal (prior_integrable K σ π s hs x)
      (ae_of_all _ fun b => gaussianPDFReal_nonneg _ _ _)]
  rfl

private theorem prior_reweight (K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (π : Fin (K + 1) → ℝ) (s : ℝ≥0) (hs : 0 < s) (x : ℝ) :
    (prior K σ π).withDensity (fun b => gaussianPDF b (s ^ 2) x) =
      ∑ k, (ENNReal.ofReal (π k) * gaussianPDF 0 (σ k ^ 2 + s ^ 2) x) •
        gaussianReal (σ k ^ 2 / (σ k ^ 2 + s ^ 2) * x)
          (σ k ^ 2 * s ^ 2 / (σ k ^ 2 + s ^ 2)) := by
  let W : Measure ℝ →+ Measure ℝ :=
    { toFun := fun μ => μ.withDensity (fun b => gaussianPDF b (s ^ 2) x)
      map_zero' := withDensity_zero_left _
      map_add' := fun μ ν => withDensity_add_measure μ ν _ }
  change W (∑ k, ENNReal.ofReal (π k) • gaussianReal 0 (σ k ^ 2)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  change (ENNReal.ofReal (π k) • gaussianReal 0 (σ k ^ 2)).withDensity _ = _
  rw [withDensity_smul_measure, gaussian_reweight _ _ (by positivity), smul_smul]
  simp only [NNReal.coe_pow]

private theorem posterior_mixture (K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (hσ₀ : σ 0 = 0) (π : Fin (K + 1) → ℝ) (hπ : π ∈ simplex K)
    (s : ℝ≥0) (hs : 0 < s) (x : ℝ) :
    posterior K σ π s x =
      ENNReal.ofReal (posteriorWeights K σ π s x 0) • Measure.dirac 0 +
        ∑ k : Fin K, ENNReal.ofReal (posteriorWeights K σ π s x k.succ) •
          gaussianReal (σ k.succ ^ 2 / (σ k.succ ^ 2 + s ^ 2) * x)
            (σ k.succ ^ 2 * s ^ 2 / (σ k.succ ^ 2 + s ^ 2)) := by
  have hpos := mixture_density_pos K σ π hπ s hs x
  have hmix : posterior K σ π s x =
      ∑ k, ENNReal.ofReal (posteriorWeights K σ π s x k) •
        gaussianReal (σ k ^ 2 / (σ k ^ 2 + s ^ 2) * x)
          (σ k ^ 2 * s ^ 2 / (σ k ^ 2 + s ^ 2)) := by
    rw [posterior, prior_sampling_lintegral K σ π hπ s hs x, prior_reweight K σ π s hs x,
      Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_smul]
    congr 1
    rw [posteriorWeights, div_eq_mul_inv,
      ENNReal.ofReal_mul (mul_nonneg (((mem_simplex_iff K π).mp hπ).1 k)
        (gaussianPDFReal_nonneg _ _ _)),
      ENNReal.ofReal_mul (((mem_simplex_iff K π).mp hπ).1 k),
      ENNReal.ofReal_inv_of_pos hpos, gaussianPDF]
    exact mul_comm _ _
  rw [hmix, Fin.sum_univ_succ, hσ₀]
  simp

private theorem likelihood_eq_prod (J K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (s : Fin J → ℝ≥0) (hs : ∀ j, 0 < s j)
    (π : Fin (K + 1) → ℝ) (hπ : π ∈ simplex K) (x : Fin J → ℝ) :
    likelihood J K σ s x π =
      ∏ j, ∑ k, π k * gaussianPDFReal 0 (σ k ^ 2 + s j ^ 2) (x j) := by
  let := prior_probability K σ π hπ
  rw [likelihood, integral_fintype_prod_eq_prod (fun j b => gaussianPDFReal b (s j ^ 2) (x j))]
  exact Finset.prod_congr rfl fun j _ => prior_integral K σ π hπ (s j) (hs j) (x j)

private theorem product_density (J : ℕ) (f : Fin J → ℝ → ℝ)
    (hn : ∀ j x, 0 ≤ f j x)
    (hi : ∀ j, Integrable (f j) volume) :
    Measure.pi (fun j => volume.withDensity (fun x => ENNReal.ofReal (f j x))) =
      volume.withDensity (fun x : Fin J → ℝ => ENNReal.ofReal (∏ j, f j (x j))) := by
  let hfinite (j : Fin J) :
      IsFiniteMeasure (volume.withDensity (fun x => ENNReal.ofReal (f j x))) :=
    isFiniteMeasure_withDensity (by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi j) (ae_of_all _ (hn j))]
      exact ENNReal.ofReal_ne_top)
  apply Measure.pi_eq
  intro A hA
  have hir : ∀ j, Integrable (f j) (volume.restrict (A j)) := fun j =>
    (hi j).mono_measure Measure.restrict_le_self
  have hip : Integrable (fun x : Fin J → ℝ => ∏ j, f j (x j))
      (volume.restrict (Set.univ.pi A)) := by
    rw [volume_pi, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod hir
  rw [withDensity_apply _ (MeasurableSet.univ_pi hA),
    ← ofReal_integral_eq_lintegral_ofReal hip
      (ae_of_all _ fun x => Finset.prod_nonneg fun j _ => hn j (x j)),
    volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun j x => f j x)]
  rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => integral_nonneg (hn j))]
  apply Finset.prod_congr rfl
  intro j _
  rw [withDensity_apply _ (hA j)]
  exact ofReal_integral_eq_lintegral_ofReal (hir j) (ae_of_all _ (hn j))

private theorem sampling_product_density (J : ℕ) (s : Fin J → ℝ≥0) (hs : ∀ j, 0 < s j)
    (b : Fin J → ℝ) :
    Measure.pi (fun j => gaussianReal (b j) (s j ^ 2)) =
      volume.withDensity (fun x : Fin J → ℝ => ENNReal.ofReal
        (∏ j, gaussianPDFReal (b j) (s j ^ 2) (x j))) := by
  have hgauss : (fun j => gaussianReal (b j) (s j ^ 2)) =
      fun j => volume.withDensity
        (fun x => ENNReal.ofReal (gaussianPDFReal (b j) (s j ^ 2) x)) := by
    funext j
    have hsj := hs j
    exact gaussianReal_of_var_ne_zero _ (by positivity)
  rw [hgauss]
  exact product_density J (fun j => gaussianPDFReal (b j) (s j ^ 2))
    (fun j => gaussianPDFReal_nonneg _ _)
    (fun j => integrable_gaussianPDFReal _ _)

private theorem mixture_measure_density (K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (π : Fin (K + 1) → ℝ) (hπ : π ∈ simplex K) (s : ℝ≥0)
    (hvar : ∀ k, σ k ^ 2 + s ^ 2 ≠ 0) :
    (∑ k, ENNReal.ofReal (π k) • gaussianReal 0 (σ k ^ 2 + s ^ 2)) =
      volume.withDensity (fun x => ENNReal.ofReal
        (∑ k, π k * gaussianPDFReal 0 (σ k ^ 2 + s ^ 2) x)) := by
  have hg : ∀ k, gaussianReal 0 (σ k ^ 2 + s ^ 2) =
      volume.withDensity (fun x => gaussianPDF 0 (σ k ^ 2 + s ^ 2) x) := fun k =>
    gaussianReal_of_var_ne_zero _ (hvar k)
  simp_rw [hg]
  ext A hA
  rw [sum_apply, withDensity_apply _ hA]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun k _ =>
    mul_nonneg (((mem_simplex_iff K π).mp hπ).1 k) (gaussianPDFReal_nonneg _ _ _))]
  rw [lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [smul_apply, withDensity_apply _ hA, smul_eq_mul]
    simp_rw [ENNReal.ofReal_mul (((mem_simplex_iff K π).mp hπ).1 k)]
    rw [lintegral_const_mul _ (by fun_prop)]
    rfl
  · intro k _
    fun_prop

private theorem mixture_product_density (J K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (s : Fin J → ℝ≥0) (hs : ∀ j, 0 < s j) (π : Fin (K + 1) → ℝ)
    (hπ : π ∈ simplex K) (hvar : ∀ j k, σ k ^ 2 + s j ^ 2 ≠ 0) :
    Measure.pi (fun j => ∑ k, ENNReal.ofReal (π k) • gaussianReal 0 (σ k ^ 2 + s j ^ 2)) =
      volume.withDensity (fun x => ENNReal.ofReal (likelihood J K σ s x π)) := by
  simp_rw [mixture_measure_density K σ π hπ _ (hvar _)]
  rw [product_density J (fun j x => ∑ k, π k * gaussianPDFReal 0 (σ k ^ 2 + s j ^ 2) x)
    (fun j x => Finset.sum_nonneg fun k _ =>
      mul_nonneg (((mem_simplex_iff K π).mp hπ).1 k) (gaussianPDFReal_nonneg _ _ _))
    (fun j => integrable_finsetSum _ fun k _ => (integrable_gaussianPDFReal _ _).const_mul (π k))]
  congr 1
  ext x
  rw [likelihood_eq_prod J K σ s hs π hπ x]

private theorem sampling_bind_density (J K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (s : Fin J → ℝ≥0) (hs : ∀ j, 0 < s j) (π : Fin (K + 1) → ℝ)
    (hπ : π ∈ simplex K)
    (hm : AEMeasurable (fun b : Fin J → ℝ => Measure.pi (fun j => gaussianReal (b j) (s j ^ 2)))
      (Measure.pi fun _ : Fin J => prior K σ π)) :
    (Measure.pi fun _ : Fin J => prior K σ π).bind
      (fun b => Measure.pi (fun j => gaussianReal (b j) (s j ^ 2))) =
        volume.withDensity (fun x => ENNReal.ofReal (likelihood J K σ s x π)) := by
  let := prior_probability K σ π hπ
  ext A hA
  rw [Measure.bind_apply hA hm, withDensity_apply _ hA]
  simp_rw [sampling_product_density J s hs, withDensity_apply _ hA]
  rw [lintegral_lintegral_swap (by fun_prop)]
  apply lintegral_congr
  intro x
  have hi : Integrable (fun b : Fin J → ℝ => ∏ j, gaussianPDFReal (b j) (s j ^ 2) (x j))
      (Measure.pi fun _ : Fin J => prior K σ π) :=
    Integrable.fintype_prod (fun j => prior_integrable K σ π (s j) (hs j) (x j))
  exact (ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun b => Finset.prod_nonneg fun j _ => gaussianPDFReal_nonneg _ _ _)).symm

private noncomputable def samplingKernel (s : ℝ≥0) : Kernel ℝ ℝ where
  toFun b := gaussianReal b (s ^ 2)
  measurable' := by fun_prop

private instance samplingKernel_markov (s : ℝ≥0) : IsMarkovKernel (samplingKernel s) where
  isProbabilityMeasure b := by change IsProbabilityMeasure (gaussianReal b (s ^ 2)); infer_instance

private noncomputable def posteriorKernel (K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (hσ₀ : σ 0 = 0) (π : Fin (K + 1) → ℝ) (hπ : π ∈ simplex K)
    (s : ℝ≥0) (hs : 0 < s) : Kernel ℝ ℝ where
  toFun x := posterior K σ π s x
  measurable' := by
    have h : posterior K σ π s = fun x =>
        ENNReal.ofReal (posteriorWeights K σ π s x 0) • Measure.dirac 0 +
          ∑ k : Fin K, ENNReal.ofReal (posteriorWeights K σ π s x k.succ) •
            gaussianReal (σ k.succ ^ 2 / (σ k.succ ^ 2 + s ^ 2) * x)
              (σ k.succ ^ 2 * s ^ 2 / (σ k.succ ^ 2 + s ^ 2)) := by
      funext x
      exact posterior_mixture K σ hσ₀ π hπ s hs x
    rw [h]
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp only [add_apply, sum_apply, smul_apply, smul_eq_mul]
    have hgauss (k : Fin K) : Measurable (fun x : ℝ =>
        gaussianReal (σ k.succ ^ 2 / (σ k.succ ^ 2 + s ^ 2) * x)
          (σ k.succ ^ 2 * s ^ 2 / (σ k.succ ^ 2 + s ^ 2)) A) :=
      (Measure.measurable_coe hA).comp (by fun_prop)
    unfold posteriorWeights
    fun_prop

private instance posteriorKernel_markov (K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (hσ₀ : σ 0 = 0) (π : Fin (K + 1) → ℝ) (hπ : π ∈ simplex K)
    (s : ℝ≥0) (hs : 0 < s) : IsMarkovKernel (posteriorKernel K σ hσ₀ π hπ s hs) where
  isProbabilityMeasure x := by
    constructor
    change posterior K σ π s x Set.univ = 1
    rw [posterior, smul_apply, withDensity_apply _ MeasurableSet.univ]
    simp only [Measure.restrict_univ, smul_eq_mul]
    rw [prior_sampling_lintegral K σ π hπ s hs x]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr
      (mixture_density_pos K σ π hπ s hs x)).ne'
      ENNReal.ofReal_ne_top

private theorem map_source_compProd {A : Type*} [MeasurableSpace A]
    (P : Measure A) [IsProbabilityMeasure P] (f : A → ℝ) (hf : Measurable f)
    (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] :
    (P ⊗ₘ κ.comap f hf).map (Prod.map f id) = P.map f ⊗ₘ κ := by
  apply Measure.ext_prod
  intro S T hS hT
  rw [Measure.map_apply (by fun_prop) (hS.prod hT)]
  change (P ⊗ₘ κ.comap f hf) ((f ⁻¹' S) ×ˢ T) = _
  rw [Measure.compProd_apply_prod (hS.preimage hf) hT,
    Measure.compProd_apply_prod hS hT]
  simp only [Kernel.comap_apply]
  exact (setLIntegral_map hS (κ.measurable_coe hT) hf).symm

private theorem bayes_compProd (K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (hσ₀ : σ 0 = 0) (π : Fin (K + 1) → ℝ) (hπ : π ∈ simplex K)
    (s : ℝ≥0) (hs : 0 < s) :
    ((∑ k, ENNReal.ofReal (π k) • gaussianReal 0 (σ k ^ 2 + s ^ 2)) ⊗ₘ
      posteriorKernel K σ hσ₀ π hπ s hs).map Prod.swap =
        prior K σ π ⊗ₘ samplingKernel s := by
  let := prior_probability K σ π hπ
  let hQ : IsProbabilityMeasure
      (∑ k, ENNReal.ofReal (π k) • gaussianReal 0 (σ k ^ 2 + s ^ 2)) := by
    constructor
    simp only [sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_sum_of_nonneg (fun k _ => ((mem_simplex_iff K π).mp hπ).1 k),
      ((mem_simplex_iff K π).mp hπ).2, ENNReal.ofReal_one]
  apply Measure.ext_prod
  intro A B hA hB
  rw [Measure.map_apply measurable_swap (hA.prod hB)]
  rw [Set.preimage_swap_prod]
  rw [Measure.compProd_apply_prod hB hA, Measure.compProd_apply_prod hA hB,
    mixture_measure_density K σ π hπ s (fun k => by positivity),
    setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop)
      ((posteriorKernel K σ hσ₀ π hπ s hs).measurable_coe hA) hB]
  have hcancel (x : ℝ) : ENNReal.ofReal
      (∑ k, π k * gaussianPDFReal 0 (σ k ^ 2 + s ^ 2) x) *
        posterior K σ π s x A = ∫⁻ b in A, gaussianPDF b (s ^ 2) x ∂prior K σ π := by
    rw [posterior, smul_apply, withDensity_apply _ hA, smul_eq_mul,
      prior_sampling_lintegral K σ π hπ s hs x, ← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr
        (mixture_density_pos K σ π hπ s hs x)).ne' ENNReal.ofReal_ne_top, one_mul]
  change (∫⁻ x in B, ENNReal.ofReal
      (∑ k, π k * gaussianPDFReal 0 (σ k ^ 2 + s ^ 2) x) * posterior K σ π s x A) = _
  simp_rw [hcancel]
  rw [lintegral_lintegral_swap (by fun_prop)]
  apply lintegral_congr
  intro b
  exact (gaussianReal_apply b (by positivity) B).symm

private theorem likelihood_pos_log (J K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (s : Fin J → ℝ≥0) (hs : ∀ j, 0 < s j) (x : Fin J → ℝ)
    (hL : ∀ π ∈ simplex K, likelihood J K σ s x π =
      ∏ j, ∑ k, π k * gaussianPDFReal 0 (σ k ^ 2 + s j ^ 2) (x j))
    (π : Fin (K + 1) → ℝ) (hπ : π ∈ simplex K) :
    0 < likelihood J K σ s x π ∧ Real.log (likelihood J K σ s x π) =
      ∑ j, Real.log (∑ k, π k * gaussianPDFReal 0 (σ k ^ 2 + s j ^ 2) (x j)) := by
  rw [hL π hπ]
  exact ⟨Finset.prod_pos fun j _ => mixture_density_pos K σ π hπ (s j) (hs j) (x j),
    Real.log_prod fun j _ => (mixture_density_pos K σ π hπ (s j) (hs j) (x j)).ne'⟩

private theorem likelihood_concave (J K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (s : Fin J → ℝ≥0) (hs : ∀ j, 0 < s j) (x : Fin J → ℝ)
    (hL : ∀ π ∈ simplex K, likelihood J K σ s x π =
      ∏ j, ∑ k, π k * gaussianPDFReal 0 (σ k ^ 2 + s j ^ 2) (x j)) :
    ConcaveOn ℝ (simplex K) (fun π => Real.log (likelihood J K σ s x π)) := by
  refine ⟨convex_simplex K, ?_⟩
  intro π hπ ρ hρ a b ha hb hab
  change a * Real.log (likelihood J K σ s x π) + b * Real.log (likelihood J K σ s x ρ) ≤
    Real.log (likelihood J K σ s x (a • π + b • ρ))
  rw [(likelihood_pos_log J K σ s hs x hL π hπ).2,
    (likelihood_pos_log J K σ s hs x hL ρ hρ).2,
    (likelihood_pos_log J K σ s hs x hL _ ((convex_simplex K) hπ hρ ha hb hab)).2]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hj := strictConcaveOn_log_Ioi.concaveOn.2
    (mixture_density_pos K σ π hπ (s j) (hs j) (x j))
    (mixture_density_pos K σ ρ hρ (s j) (hs j) (x j)) ha hb hab
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum] using hj

private theorem likelihood_continuousOn (J K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (s : Fin J → ℝ≥0) (x : Fin J → ℝ)
    (hL : ∀ π ∈ simplex K, likelihood J K σ s x π =
      ∏ j, ∑ k, π k * gaussianPDFReal 0 (σ k ^ 2 + s j ^ 2) (x j)) :
    ContinuousOn (likelihood J K σ s x) (simplex K) := by
  have hc : Continuous (fun π : Fin (K + 1) → ℝ =>
      ∏ j, ∑ k, π k * gaussianPDFReal 0 (σ k ^ 2 + s j ^ 2) (x j)) := by fun_prop
  exact hc.continuousOn.congr fun π hπ => hL π hπ

private theorem likelihood_maximizer (J K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (s : Fin J → ℝ≥0) (hs : ∀ j, 0 < s j) (x : Fin J → ℝ)
    (hL : ∀ π ∈ simplex K, likelihood J K σ s x π =
      ∏ j, ∑ k, π k * gaussianPDFReal 0 (σ k ^ 2 + s j ^ 2) (x j)) :
    ∃ πHat ∈ simplex K,
      (∀ ρ ∈ simplex K, likelihood J K σ s x ρ ≤ likelihood J K σ s x πHat) ∧
      (∀ ρ ∈ simplex K,
        -Real.log (likelihood J K σ s x πHat) ≤ -Real.log (likelihood J K σ s x ρ)) := by
  obtain ⟨πHat, hπHat, hmax⟩ := (compact_simplex K).exists_isMaxOn
    ⟨_, null_vertex_mem_simplex K⟩ (likelihood_continuousOn J K σ s x hL)
  refine ⟨πHat, hπHat, hmax, fun ρ hρ => ?_⟩
  exact neg_le_neg (Real.log_le_log (likelihood_pos_log J K σ s hs x hL ρ hρ).1 (hmax hρ))

private theorem penalized_maximizer (J K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (s : Fin J → ℝ≥0) (hs : ∀ j, 0 < s j) (x : Fin J → ℝ)
    (hL : ∀ π ∈ simplex K, likelihood J K σ s x π =
      ∏ j, ∑ k, π k * gaussianPDFReal 0 (σ k ^ 2 + s j ^ 2) (x j))
    (c : ℝ) (hc : 0 < c) :
    ∃ πHat ∈ simplex K, 0 < πHat 0 ∧
      (∀ ρ ∈ simplex K,
        likelihood J K σ s x ρ * (ρ 0) ^ c ≤
          likelihood J K σ s x πHat * (πHat 0) ^ c) ∧
      (∀ ρ ∈ simplex K, likelihood J K σ s x ρ = likelihood J K σ s x πHat →
        ρ 0 ≤ πHat 0) := by
  have hcont : ContinuousOn (fun π => likelihood J K σ s x π * (π 0) ^ c) (simplex K) :=
    (likelihood_continuousOn J K σ s x hL).mul
      ((Real.continuous_rpow_const hc.le).comp (continuous_apply 0)).continuousOn
  obtain ⟨πHat, hπHat, hmax⟩ := (compact_simplex K).exists_isMaxOn
    ⟨_, null_vertex_mem_simplex K⟩ hcont
  have hπHat₀ := ((mem_simplex_iff K πHat).mp hπHat).1 0
  have hnull : 0 < πHat 0 := by
    have hpositive : 0 < likelihood J K σ s x πHat * (πHat 0) ^ c := by
      apply lt_of_lt_of_le _ (hmax (null_vertex_mem_simplex K))
      simpa using (likelihood_pos_log J K σ s hs x hL _ (null_vertex_mem_simplex K)).1
    by_contra h
    have hz := le_antisymm (le_of_not_gt h) hπHat₀
    simp only [hz, Real.zero_rpow hc.ne', mul_zero, lt_self_iff_false] at hpositive
  refine ⟨πHat, hπHat, hnull, hmax, fun ρ hρ heq => ?_⟩
  apply (Real.rpow_le_rpow_iff (((mem_simplex_iff K ρ).mp hρ).1 0) hπHat₀ hc).mp
  apply (mul_le_mul_iff_right₀ (likelihood_pos_log J K σ s hs x hL πHat hπHat).1).mp
  have hbound : likelihood J K σ s x ρ * (ρ 0) ^ c ≤
      likelihood J K σ s x πHat * (πHat 0) ^ c := hmax hρ
  rwa [heq] at hbound

/-- **Adaptive shrinkage with a unimodal Gaussian-mixture prior.** Independent effects have a
common spike-and-normal-mixture prior on a fixed positive increasing scale grid, and their
estimates have conditionally independent normal sampling distributions with positive standard
errors. The estimates are independent with the displayed product mixture likelihood. Its
logarithm is the displayed sum of logarithms and is concave on the simplex, so maximizing it is
a convex optimization problem. Each posterior is an atom at zero plus normal components with
Bayes weights and the usual normal-normal posterior means and variances, including at fitted
weights. A null-favouring Dirichlet-type penalty multiplies the likelihood by `π₀ ^ c`, `c > 0`;
its maximizer has positive null weight and maximizes that weight among fits of equal likelihood.

The finite grid's being large and dense is a numerical design recommendation, not topological
density of a finite subset of the positive reals. Conditional laws are equal almost everywhere,
as is necessary for regular conditional distributions. The penalty family leaves its strength
unspecified, as in the page's practical refinement.

Source: M. Stephens, "False discovery rates: a new deal", Biostatistics 18 (2017), 275–294,
https://doi.org/10.1093/biostatistics/kxw041, Section 2, Equations (2.1)–(2.8). The positivity
of the likelihood and the existence of its maximizer on the simplex, the posterior weights, means
and variances, and the two properties of the penalized maximizer are derived here; Section 2
describes its penalty only in words. -/
public theorem adaptive_shrinkage_model {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (J K : ℕ)
    (σ : Fin (K + 1) → ℝ≥0) (hσ₀ : σ 0 = 0) (hσ : StrictMono σ)
    (s : Fin J → ℝ≥0) (hs : ∀ j, 0 < s j)
    (π : Fin (K + 1) → ℝ) (hπ : π ∈ simplex K)
    (β βHat : Fin J → Ω → ℝ)
    (hβ : ∀ j, Measurable (β j)) (hβHat : ∀ j, Measurable (βHat j))
    (hpriorIndep : iIndepFun β μ)
    (hpriorLaw : ∀ j, μ.map (β j) = prior K σ π)
    (hlikelihood : condDistrib (fun ω j => βHat j ω) (fun ω j => β j ω) μ
      =ᵐ[μ.map (fun ω j => β j ω)]
        fun b => Measure.pi (fun j => gaussianReal (b j) (s j ^ 2))) :
    prior K σ π = ENNReal.ofReal (π 0) • Measure.dirac 0 +
      ∑ k : Fin K, ENNReal.ofReal (π k.succ) • gaussianReal 0 (σ k.succ ^ 2) ∧
    iIndepFun βHat μ ∧
    (∀ j, μ.map (βHat j) =
      ∑ k, ENNReal.ofReal (π k) • gaussianReal 0 (σ k ^ 2 + s j ^ 2)) ∧
    (∀ ρ ∈ simplex K, ∀ x : Fin J → ℝ,
      likelihood J K σ s x ρ =
        ∏ j, ∑ k, ρ k * gaussianPDFReal 0 (σ k ^ 2 + s j ^ 2) (x j)) ∧
    μ.map (fun ω j => βHat j ω) =
      volume.withDensity (fun x => ENNReal.ofReal (likelihood J K σ s x π)) ∧
    (∀ x : Fin J → ℝ,
      (∀ ρ ∈ simplex K, 0 < likelihood J K σ s x ρ ∧
        Real.log (likelihood J K σ s x ρ) =
          ∑ j, Real.log (∑ k, ρ k * gaussianPDFReal 0 (σ k ^ 2 + s j ^ 2) (x j))) ∧
      ConcaveOn ℝ (simplex K) (fun ρ => Real.log (likelihood J K σ s x ρ)) ∧
      ConvexOn ℝ (simplex K) (fun ρ => -Real.log (likelihood J K σ s x ρ)) ∧
      (∃ πHat ∈ simplex K,
        (∀ ρ ∈ simplex K, likelihood J K σ s x ρ ≤ likelihood J K σ s x πHat) ∧
        (∀ ρ ∈ simplex K,
          -Real.log (likelihood J K σ s x πHat) ≤ -Real.log (likelihood J K σ s x ρ))) ∧
      (∀ c : ℝ, 0 < c → ∃ πHat ∈ simplex K, 0 < πHat 0 ∧
        (∀ ρ ∈ simplex K,
          likelihood J K σ s x ρ * (ρ 0) ^ c ≤
            likelihood J K σ s x πHat * (πHat 0) ^ c) ∧
        (∀ ρ ∈ simplex K, likelihood J K σ s x ρ = likelihood J K σ s x πHat →
          ρ 0 ≤ πHat 0))) ∧
    (∀ ρ ∈ simplex K, ∀ j : Fin J, ∀ x : ℝ,
      posteriorWeights K σ ρ (s j) x ∈ simplex K ∧
      posterior K σ ρ (s j) x =
        ENNReal.ofReal (posteriorWeights K σ ρ (s j) x 0) • Measure.dirac 0 +
          ∑ k : Fin K, ENNReal.ofReal (posteriorWeights K σ ρ (s j) x k.succ) •
            gaussianReal
              ((σ k.succ ^ 2 : ℝ≥0) / (σ k.succ ^ 2 + s j ^ 2) * x)
              (σ k.succ ^ 2 * s j ^ 2 / (σ k.succ ^ 2 + s j ^ 2))) ∧
    (∀ j, condDistrib (β j) (βHat j) μ =ᵐ[μ.map (βHat j)]
      fun x => posterior K σ π (s j) x) := by
  have hL : ∀ ρ ∈ simplex K, ∀ x : Fin J → ℝ, likelihood J K σ s x ρ =
      ∏ j, ∑ k, ρ k * gaussianPDFReal 0 (σ k ^ 2 + s j ^ 2) (x j) :=
    fun ρ hρ x => likelihood_eq_prod J K σ s hs ρ hρ x
  have hB : Measurable (fun ω j => β j ω) := Measurable.of_eval hβ
  have hBH : Measurable (fun ω j => βHat j ω) := Measurable.of_eval hβHat
  have hP : μ.map (fun ω j => β j ω) = Measure.pi (fun _ : Fin J => prior K σ π) := by
    rw [iIndepFun.map_fun_eq_pi_map (fun j => (hβ j).aemeasurable) hpriorIndep]
    congr 1
    funext j
    exact hpriorLaw j
  have hm : AEMeasurable
      (fun b : Fin J → ℝ => Measure.pi (fun j => gaussianReal (b j) (s j ^ 2)))
      (Measure.pi fun _ : Fin J => prior K σ π) := by
    rw [← hP]
    exact (Kernel.measurable (condDistrib (fun ω j => βHat j ω)
      (fun ω j => β j ω) μ)).aemeasurable.congr hlikelihood
  have hmap := condDistrib_comp_map (μ := μ) hB.aemeasurable hBH.aemeasurable
  change (μ.map (fun ω j => β j ω)).bind
    (condDistrib (fun ω j => βHat j ω) (fun ω j => β j ω) μ) =
      μ.map (fun ω j => βHat j ω) at hmap
  have hdensity : μ.map (fun ω j => βHat j ω) =
      volume.withDensity (fun x => ENNReal.ofReal (likelihood J K σ s x π)) := by
    rw [← hmap, Measure.bind_congr_right hlikelihood, hP]
    exact sampling_bind_density J K σ s hs π hπ hm
  have hproduct : μ.map (fun ω j => βHat j ω) =
      Measure.pi (fun j => ∑ k, ENNReal.ofReal (π k) • gaussianReal 0 (σ k ^ 2 + s j ^ 2)) :=
    hdensity.trans (mixture_product_density J K σ s hs π hπ (fun j k => by
      have hσk : 0 ≤ σ k := by simpa only [hσ₀] using hσ.monotone (Fin.zero_le k)
      exact ne_of_gt (add_pos_of_nonneg_of_pos
        (by simpa only [pow_two] using mul_nonneg hσk hσk) (pow_pos (hs j) 2)))).symm
  let hprob (j : Fin J) :
      IsProbabilityMeasure (∑ k, ENNReal.ofReal (π k) • gaussianReal 0 (σ k ^ 2 + s j ^ 2)) := by
    constructor
    simp only [sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_sum_of_nonneg (fun k _ => ((mem_simplex_iff K π).mp hπ).1 k),
      ((mem_simplex_iff K π).mp hπ).2, ENNReal.ofReal_one]
  have hmarg (j : Fin J) : μ.map (βHat j) =
      ∑ k, ENNReal.ofReal (π k) • gaussianReal 0 (σ k ^ 2 + s j ^ 2) := by
    have h := congrArg (fun ν : Measure (Fin J → ℝ) => ν.map (fun x => x j)) hproduct
    rw [Measure.map_map (measurable_pi_apply j) hBH, Measure.pi_map_eval] at h
    simpa only [Function.comp_def, measure_univ, Finset.prod_const_one, one_smul] using h
  refine ⟨prior_split K σ hσ₀ π, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply (iIndepFun_iff_map_fun_eq_pi_map (fun j => (hβHat j).aemeasurable)).mpr
    simpa only [hmarg] using hproduct
  · exact hmarg
  · exact hL
  · exact hdensity
  · intro x
    have hLx := fun ρ hρ => hL ρ hρ x
    have hconcave := likelihood_concave J K σ s hs x hLx
    exact ⟨fun ρ hρ => likelihood_pos_log J K σ s hs x hLx ρ hρ,
      hconcave, hconcave.neg, likelihood_maximizer J K σ s hs x hLx,
      penalized_maximizer J K σ s hs x hLx⟩
  · intro ρ hρ j x
    exact ⟨posteriorWeights_mem_simplex K σ ρ hρ (s j) (hs j) x,
      posterior_mixture K σ hσ₀ ρ hρ (s j) (hs j) x⟩
  · intro j
    let κ := samplingKernel (s j)
    let η := posteriorKernel K σ hσ₀ π hπ (s j) (hs j)
    have hc : condDistrib (βHat j) (fun ω i => β i ω) μ =ᵐ[μ.map (fun ω i => β i ω)]
        κ.comap (fun b : Fin J → ℝ => b j) (measurable_pi_apply j) := by
      have hcomp := condDistrib_comp (μ := μ) hB.aemeasurable hBH.aemeasurable
        (measurable_pi_apply j)
      filter_upwards [hcomp, hlikelihood] with b hb hbl
      change condDistrib (βHat j) (fun ω i => β i ω) μ b = gaussianReal (b j) (s j ^ 2)
      change condDistrib (βHat j) (fun ω i => β i ω) μ b =
        ((condDistrib (fun ω i => βHat i ω) (fun ω i => β i ω) μ).map
          (fun b : Fin J → ℝ => b j)) b at hb
      rw [hb, Kernel.map_apply _ (measurable_pi_apply j), hbl, Measure.pi_map_eval]
      simp only [measure_univ, Finset.prod_const_one, one_smul]
    have hp : μ.map (fun ω => (β j ω, βHat j ω)) = prior K σ π ⊗ₘ κ := by
      calc μ.map (fun ω => (β j ω, βHat j ω))
        _ = (μ.map (fun ω => ((fun i => β i ω), βHat j ω))).map
            (Prod.map (fun b : Fin J → ℝ => b j) id) := by
          rw [Measure.map_map (by fun_prop) (hB.prodMk (hβHat j))]
          rfl
        _ = ((μ.map (fun ω i => β i ω)) ⊗ₘ
            condDistrib (βHat j) (fun ω i => β i ω) μ).map
              (Prod.map (fun b : Fin J → ℝ => b j) id) := by
          rw [compProd_map_condDistrib hB.aemeasurable (hβHat j).aemeasurable]
        _ = ((μ.map (fun ω i => β i ω)) ⊗ₘ
            κ.comap (fun b : Fin J → ℝ => b j) (measurable_pi_apply j)).map
              (Prod.map (fun b : Fin J → ℝ => b j) id) := by
          rw [Measure.compProd_congr hc]
        _ = (μ.map (fun ω i => β i ω)).map (fun b => b j) ⊗ₘ κ :=
          map_source_compProd _ _ (measurable_pi_apply j) κ
        _ = prior K σ π ⊗ₘ κ := by
          rw [Measure.map_map (measurable_pi_apply j) hB]
          change μ.map (β j) ⊗ₘ κ = _
          rw [hpriorLaw j]
    have hb := bayes_compProd K σ hσ₀ π hπ (s j) (hs j)
    have hswap : μ.map (fun ω => (βHat j ω, β j ω)) = μ.map (βHat j) ⊗ₘ η := by
      calc μ.map (fun ω => (βHat j ω, β j ω))
        _ = (μ.map (fun ω => (β j ω, βHat j ω))).map Prod.swap := by
          rw [Measure.map_map measurable_swap ((hβ j).prodMk (hβHat j))]
          rfl
        _ = (prior K σ π ⊗ₘ κ).map Prod.swap := by rw [hp]
        _ = μ.map (βHat j) ⊗ₘ η := by
          rw [← hb, Measure.map_map measurable_swap (by fun_prop), hmarg j]
          simp only [Function.comp_def, Prod.swap_swap]
          change (Measure.map id _) = _
          rw [Measure.map_id]
    exact condDistrib_ae_eq_of_measure_eq_compProd (hβHat j).aemeasurable
      (hβ j).aemeasurable hswap

end WantedExt.Biology.AdaptiveShrinkageWanted
