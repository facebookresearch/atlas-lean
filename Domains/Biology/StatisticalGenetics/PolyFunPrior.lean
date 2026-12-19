/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.StratifiedLDScore
public import Domains.Biology.StatisticalGenetics.FineMapping
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Positivity

/-!
# Point-normal priors in statistical fine-mapping

The point mass contributes no first or second moment, while the nondegenerate slab gives
no mass to zero. Normalizing the resulting variances cancels the common slab variance,
even in the posterior formula with signed evidence and totalized division.

## References

* [O. Weissbrod, F. Hormozdiari, C. Benner et al., *Functionally informed fine-mapping and
  polygenic localization of complex trait heritability* (Results, Eq. (1); Online Methods,
  PolyFun fine-mapping method, Eq. (2))][weissbrod2020polyfun].
-/

@[expose] public section

namespace MathlibExt.Biology.StatisticalGenetics.FineMapping

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

private theorem off_atom {v : ℝ≥0} (hv : 0 < v) (x : ℝ) :
    gaussianReal 0 v {x}ᶜ = 1 := by
  have h : gaussianReal 0 v {x} = 0 :=
    gaussianReal_absolutelyContinuous 0 hv.ne' (measure_singleton x)
  rw [measure_compl (measurableSet_singleton x) (measure_ne_top _ _), h, tsub_zero, measure_univ]

private theorem measurable_effect {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {β : Ω → ℝ} {p v : ℝ≥0} (hv : 0 < v)
    (hl : μ.map β = (p : ℝ≥0∞) • gaussianReal 0 v + ((1 - p : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0)
    (h0 : p = 0 → AEMeasurable β μ) : AEMeasurable β μ := by
  by_contra hm
  have hp : p ≠ 0 := fun h => hm (h0 h)
  have hd : ∃ x : ℝ, μ.map β = Measure.dirac x := by
    rw [Measure.map_def, dite_eq_right hm, ite_eq_right (NeZero.ne μ)]
    exact ⟨_, rfl⟩
  obtain ⟨x, hx⟩ := hd
  have h : μ.map β {x}ᶜ = 0 := by
    rw [hx, Measure.dirac_apply' _ (measurableSet_singleton x).compl]
    simp
  rw [hl, add_apply, smul_apply, off_atom hv, smul_eq_mul, mul_one] at h
  exact hp (by simpa using ((add_eq_zero_iff_of_nonneg zero_le zero_le).mp h).1)

private theorem mixture_integral {p v : ℝ≥0} {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 v)) (h0 : f 0 = 0) :
    (∫ x, f x ∂((p : ℝ≥0∞) • gaussianReal 0 v + ((1 - p : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0)) =
      (p : ℝ) * ∫ x, f x ∂gaussianReal 0 v := by
  have hd : Integrable f (Measure.dirac 0) := integrable_dirac (by simp)
  rw [integral_add_measure (hf.smul_measure ENNReal.coe_ne_top)
    (hd.smul_measure ENNReal.coe_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, h0, smul_zero, add_zero, smul_eq_mul, ENNReal.coe_toReal]

private theorem slab_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {β : Ω → ℝ} {p v : ℝ≥0} (hv : 0 < v)
    (hl : μ.map β = (p : ℝ≥0∞) • gaussianReal 0 v + ((1 - p : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0)
    (hm : AEMeasurable β μ) :
    (∫ ω, β ω ∂μ) = 0 ∧ μ.real {ω | β ω ≠ 0} = (p : ℝ) ∧
      μ.real {ω | β ω ≠ 0} = variance β μ / (v : ℝ) := by
  have mean : (∫ ω, β ω ∂μ) = 0 := by
    have hi : Integrable id (gaussianReal 0 v) := (memLp_id_gaussianReal 1).integrable (by simp)
    change (∫ ω, id (β ω) ∂μ) = 0
    rw [← integral_map hm measurable_id.aestronglyMeasurable, hl, mixture_integral hi rfl]
    simp [id, integral_id_gaussianReal]
  have weight : μ.real {ω | β ω ≠ 0} = (p : ℝ) := by
    change (μ (β ⁻¹' ({0}ᶜ : Set ℝ))).toReal = _
    rw [← Measure.map_apply_of_aemeasurable hm (measurableSet_singleton _).compl, hl,
      add_apply, smul_apply, smul_apply, off_atom hv,
      Measure.dirac_apply' _ (measurableSet_singleton _).compl]
    simp
  have hg : (∫ x, x ^ 2 ∂gaussianReal 0 v) = (v : ℝ) := by
    have hg := variance_fun_id_gaussianReal (μ := 0) (v := v)
    have hm' : AEMeasurable (fun x : ℝ => x) (gaussianReal 0 v) := measurable_id.aemeasurable
    rw [variance_eq_integral hm', integral_id_gaussianReal] at hg
    simpa only [sub_zero] using hg
  have hi : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 v) := by
    change MemLp id 2 (gaussianReal 0 v)
    simpa using (memLp_id_gaussianReal (μ := 0) (v := v) 2)
  have hv' : (v : ℝ) ≠ 0 := by positivity
  refine ⟨mean, weight, ?_⟩
  rw [weight, variance_eq_integral hm, mean]
  simp only [sub_zero]
  rw [← integral_map hm (show AEStronglyMeasurable (fun x : ℝ => x ^ 2) (μ.map β) by fun_prop),
    hl, mixture_integral hi.integrable_sq (by simp), hg, mul_div_cancel_right₀ _ hv']

/-- **Sharp measurability criterion for PolyFun.** Given point-normal pushforwards on a
probability space with common positive slab variance, the following conclusions hold exactly
when the zero-weight effects are a.e. measurable. Effects are centered and their causal
probabilities equal their slab weights and their variances divided by the slab variance.
On every locus with positive prior mass, both normalizations agree and give identical
single-effect scores for arbitrary real evidence, with division by zero returning zero.
A compatible stratified LD-score model has these same variances. The equivalence, totalized
normalization and raw-moment comparison are derived here.

Source: [O. Weissbrod, F. Hormozdiari, C. Benner et al., *Functionally informed fine-mapping and
polygenic localization of complex trait heritability* (Results, Eq. (1); Online Methods,
PolyFun fine-mapping method, Eq. (2))][weissbrod2020polyfun]. -/
theorem polyfun_iff_measurable_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : ℕ) (β : Fin M → Ω → ℝ) (p : Fin M → ℝ≥0)
    (σc2 : ℝ≥0) (hσc2 : 0 < σc2)
    (hprior : ∀ i, μ.map (β i) = (p i : ℝ≥0∞) • gaussianReal 0 σc2 +
      ((1 - p i : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0) :
    (∀ i, p i = 0 → AEMeasurable (β i) μ) ↔
    (∀ i, (∫ ω, β i ω ∂μ) = 0 ∧ μ.real {ω | β i ω ≠ 0} = (p i : ℝ) ∧
      μ.real {ω | β i ω ≠ 0} = variance (β i) μ / (σc2 : ℝ)) ∧
    (∀ locus : Finset (Fin M), 0 < ∑ i ∈ locus, μ.real {ω | β i ω ≠ 0} →
      ∃ w : PriorWeights locus,
        (∀ i : locus,
          w i = μ.real {ω | β i ω ≠ 0} / (∑ j ∈ locus, μ.real {ω | β j ω ≠ 0}) ∧
          w i = variance (β i) μ / (∑ j ∈ locus, variance (β j) μ)) ∧
        (∑ i : locus, w i) = 1 ∧
        (∀ (BF : locus → ℝ) (i : locus),
          pip w BF i = normalizedWeightedEvidence (fun j : locus => variance (β j) μ) BF i)) ∧
    (∀ (N : ℕ) (D : StratifiedLDScore.Model μ N M), D.beta = β →
      ∀ i, variance (β i) μ = D.sigma2 i) := by
  constructor
  case mpr =>
    intro h i hi
    have hz : μ {ω | β i ω ≠ 0} = 0 := by
      apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
      simpa only [hi, NNReal.coe_zero] using (h.1 i).2.1
    have he : β i =ᵐ[μ] fun _ => 0 := ae_iff.mpr hz
    exact aemeasurable_const.congr he.symm
  intro hzero
  have hm (i) := measurable_effect hσc2 (hprior i) (hzero i)
  have moments (i) := slab_moments hσc2 (hprior i) (hm i)
  refine ⟨moments, ?_, ?_⟩
  · intro locus hpos
    let a (i : Fin M) := μ.real {ω | β i ω ≠ 0}
    let b (i : Fin M) := variance (β i) μ
    let A := ∑ j ∈ locus, a j
    let B := ∑ j ∈ locus, b j
    have ha : 0 < A := hpos
    have hv : (σc2 : ℝ) ≠ 0 := by positivity
    have scale (i) : a i = b i / (σc2 : ℝ) := (moments i).2.2
    have total : A = B / (σc2 : ℝ) := by
      simp only [A, B, scale, Finset.sum_div]
    have hb : B ≠ 0 := by
      intro h
      rw [total, h, zero_div] at ha
      exact lt_irrefl _ ha
    let w : PriorWeights locus :=
      { weight := fun i => a i / A
        weight_nonneg := fun i => div_nonneg measureReal_nonneg ha.le
        sum_weight := by
          rw [← Finset.sum_div, Finset.sum_coe_sort locus a]
          exact div_self ha.ne' }
    have hw (i : locus) : w i = b i / B := by
      change a i / A = _
      rw [scale, total, div_div_div_cancel_right₀ hv]
    refine ⟨w, fun i => ⟨rfl, hw i⟩, w.sum_weight, ?_⟩
    intro BF i
    change w i * BF i / (∑ j, w j * BF j) = b i * BF i / (∑ j : locus, b j * BF j)
    simp only [hw, div_mul_eq_mul_div, ← Finset.sum_div, div_div_div_cancel_right₀ hb]
  · intro N D he i
    rw [variance_eq_integral (hm i), (moments i).1]
    simpa only [he, sub_zero, sq, ↓reduceIte] using D.integral_beta_mul i i

end MathlibExt.Biology.StatisticalGenetics.FineMapping
