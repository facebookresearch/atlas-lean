/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.BOLTLMMVariational

import MathlibExt.InformationTheory.ScalarGaussianKL

/-!
# Spike-and-slab variational KL and ELBO

Spike-and-slab factors, their coordinate divergences, and the variational ELBO
for Gaussian regression with interior mixing probabilities and positive variances.
The proof separates the mutually singular spike and slab, reuses scalar Gaussian KL,
and applies the product residual-integral identity.

Source: H. Loya, G. Kalantzis, F. Cooper and P. F. Palamara,
"A scalable variational inference approach for increased mixed-model association power",
Nature Genetics (2025), Methods, equations (1)–(4),
https://doi.org/10.1038/s41588-024-02044-7.
-/

@[expose] public section

namespace WantedExt.Biology.SpikeAndSlabELBOWanted

open MeasureTheory ProbabilityTheory InformationTheory
open MathlibExt.Biology.StatisticalGenetics.BOLTLMMVariational
open scoped ENNReal

/-- A variational factor `ψ δ₀ + (1 - ψ) N(μ, s²)`, with spike probability `ψ`
and slab standard deviation `s`. Its probability interpretation requires `0 < ψ < 1`
and `s > 0`. -/
noncomputable def spikeAndSlabFactor (ψ μ s : ℝ) : Measure ℝ :=
  ENNReal.ofReal ψ • Measure.dirac 0 +
    ENNReal.ofReal (1 - ψ) • gaussianReal μ (Real.toNNReal (s ^ 2))

/-- Bernoulli divergence of the spike probabilities plus the variational slab weight
times the Gaussian divergence from `N(μ, s²)` to `N(0, σ2)`. -/
noncomputable def spikeAndSlabKL (p₀ σ2 ψ μ s : ℝ) : ℝ :=
  ψ * Real.log (ψ / p₀) + (1 - ψ) * Real.log ((1 - ψ) / (1 - p₀)) +
    (1 - ψ) / 2 * ((μ ^ 2 + s ^ 2) / σ2 - 1 - Real.log (s ^ 2 / σ2))

private lemma component_llr (q₁ q₂ p₁ p₂ : Measure ℝ)
    [IsFiniteMeasure q₁] [IsFiniteMeasure q₂]
    [IsFiniteMeasure p₁] [IsFiniteMeasure p₂]
    (hq : q₁ ≪ p₁) (hqp : q₂ ⟂ₘ p₁) (hp : p₁ ⟂ₘ p₂) :
    llr (q₁ + q₂) (p₁ + p₂) =ᵐ[q₁] llr q₁ p₁ := by
  filter_upwards [hq.ae_le (Measure.rnDeriv_add_right_of_mutuallySingular
    (μ := q₁ + q₂) hp), hq.ae_le (Measure.rnDeriv_add_of_mutuallySingular q₁ q₂ p₁ hqp)]
    with x hx hy
  simp only [llr, hx, hy]

private lemma prior_eq (p₀ σ2 : ℝ) (hp₀_pos : 0 < p₀) (hp₀_lt_one : p₀ < 1) :
    mixturePrior (Real.toNNReal (1 - p₀)) (Real.toNNReal σ2) 0 =
      ENNReal.ofReal p₀ • Measure.dirac 0 +
        ENNReal.ofReal (1 - p₀) • gaussianReal 0 (Real.toNNReal σ2) := by
  have hw : (1 - Real.toNNReal (1 - p₀) : NNReal) = Real.toNNReal p₀ := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (by simpa using hp₀_pos.le), NNReal.coe_one,
      Real.coe_toNNReal _ (sub_nonneg.mpr hp₀_lt_one.le), Real.coe_toNNReal _ hp₀_pos.le]
    ring
  simp only [mixturePrior, gaussianReal_zero_var, hw, ENNReal.ofReal]
  exact add_comm _ _

private lemma factor_probability (ψ μ s : ℝ) (hψ_pos : 0 < ψ) (hψ_lt_one : ψ < 1) :
    IsProbabilityMeasure (spikeAndSlabFactor ψ μ s) := by
  constructor
  simp only [spikeAndSlabFactor, add_apply, smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hψ_pos.le (sub_nonneg.mpr hψ_lt_one.le)]
  norm_num

private lemma weighted_llr (q p : Measure ℝ) [IsFiniteMeasure q] [IsFiniteMeasure p]
    (hq : q ≪ p) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    llr (ENNReal.ofReal a • q) (ENNReal.ofReal b • p) =ᵐ[q]
      fun x => llr q p x + Real.log (a / b) := by
  let : IsFiniteMeasure (ENNReal.ofReal b • p) :=
    Measure.smul_finite p ENNReal.ofReal_ne_top
  have hb0 : ENNReal.ofReal b ≠ 0 := (ENNReal.ofReal_pos.mpr hb).ne'
  filter_upwards [llr_smul_left (hq.smul_right hb0) (ENNReal.ofReal a)
    (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top,
    llr_smul_right hq (ENNReal.ofReal b) hb0 ENNReal.ofReal_ne_top] with x hx hy
  rw [hx, hy, ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hb.le,
    Real.log_div ha.ne' hb.ne']
  ring

private lemma slab_kl (μ s σ2 : ℝ) (hs : 0 < s) (hσ2 : 0 < σ2) :
    let g := gaussianReal μ (Real.toNNReal (s ^ 2))
    let g₀ := gaussianReal 0 (Real.toNNReal σ2)
    g ≪ g₀ ∧ Integrable (llr g g₀) g ∧
      (klDiv g g₀).toReal =
        ((μ ^ 2 + s ^ 2) / σ2 - 1 - Real.log (s ^ 2 / σ2)) / 2 := by
  dsimp only
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have hlog : Real.log (σ2 / s ^ 2) = -Real.log (s ^ 2 / σ2) := by
    rw [Real.log_div hσ2.ne' hs2.ne', Real.log_div hs2.ne' hσ2.ne']
    ring
  have hn : 0 ≤ MathlibExt.InformationTheory.ScalarGaussianKL.scalarGaussianKLReal
      μ 0 (s ^ 2) σ2 := by
    unfold MathlibExt.InformationTheory.ScalarGaussianKL.scalarGaussianKLReal
    rw [sub_zero, hlog, add_div]
    have hl := Real.log_le_sub_one_of_pos (div_pos hs2 hσ2)
    have hm := div_nonneg (sq_nonneg μ) hσ2.le
    linarith
  have he := MathlibExt.InformationTheory.ScalarGaussianKL.klDiv_gaussianReal
    μ 0 (Real.toNNReal (s ^ 2)) (Real.toNNReal σ2)
    (Real.toNNReal_pos.mpr hs2) (Real.toNNReal_pos.mpr hσ2)
  simp only [Real.coe_toNNReal _ hs2.le, Real.coe_toNNReal _ hσ2.le] at he
  have hf : klDiv (gaussianReal μ (Real.toNNReal (s ^ 2)))
      (gaussianReal 0 (Real.toNNReal σ2)) ≠ ∞ := by
    rw [he]
    exact ENNReal.ofReal_ne_top
  refine ⟨(klDiv_ne_top_iff.mp hf).1, (klDiv_ne_top_iff.mp hf).2, ?_⟩
  rw [he, ENNReal.toReal_ofReal hn]
  unfold MathlibExt.InformationTheory.ScalarGaussianKL.scalarGaussianKLReal
  rw [sub_zero, hlog]
  ring

private lemma factor_kl (p₀ σ2 ψ μ s : ℝ) (hp₀_pos : 0 < p₀)
    (hp₀_lt_one : p₀ < 1) (hσ2 : 0 < σ2) (hψ_pos : 0 < ψ)
    (hψ_lt_one : ψ < 1) (hs : 0 < s) :
    let π := mixturePrior (Real.toNNReal (1 - p₀)) (Real.toNNReal σ2) 0
    let q := spikeAndSlabFactor ψ μ s
    IsAdmissible π q ∧ klDiv q π ≠ ∞ ∧
      (klDiv q π).toReal = spikeAndSlabKL p₀ σ2 ψ μ s := by
  dsimp only
  rw [prior_eq p₀ σ2 hp₀_pos hp₀_lt_one]
  let g := gaussianReal μ (Real.toNNReal (s ^ 2))
  let g₀ := gaussianReal 0 (Real.toNNReal σ2)
  let a := ENNReal.ofReal ψ
  let b := ENNReal.ofReal (1 - ψ)
  let c := ENNReal.ofReal p₀
  let d := ENNReal.ofReal (1 - p₀)
  let q := a • Measure.dirac (0 : ℝ) + b • g
  let p := c • Measure.dirac (0 : ℝ) + d • g₀
  change IsAdmissible p q ∧ klDiv q p ≠ ∞ ∧
    (klDiv q p).toReal = spikeAndSlabKL p₀ σ2 ψ μ s
  have hψc : 0 < 1 - ψ := sub_pos.mpr hψ_lt_one
  have hpc : 0 < 1 - p₀ := sub_pos.mpr hp₀_lt_one
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr hψ_pos).ne'
  have hb : b ≠ 0 := (ENNReal.ofReal_pos.mpr hψc).ne'
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr hp₀_pos).ne'
  have hd : d ≠ 0 := (ENNReal.ofReal_pos.mpr hpc).ne'
  let : IsFiniteMeasure (a • Measure.dirac (0 : ℝ)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  let : IsFiniteMeasure (b • g) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  let : IsFiniteMeasure (c • Measure.dirac (0 : ℝ)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  let : IsFiniteMeasure (d • g₀) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  let : IsProbabilityMeasure q := factor_probability ψ μ s hψ_pos hψ_lt_one
  let : IsProbabilityMeasure p := by
    have h := isProbabilityMeasure_mixturePrior
      (p := Real.toNNReal (1 - p₀)) (by simpa using hp₀_pos.le) (Real.toNNReal σ2) 0
    simpa only [prior_eq p₀ σ2 hp₀_pos hp₀_lt_one] using h
  obtain ⟨hgac, hgint, hgkl⟩ := slab_kl μ s σ2 hs hσ2
  change g ≪ g₀ at hgac
  change Integrable (llr g g₀) g at hgint
  change (klDiv g g₀).toReal = _ at hgkl
  let : NullSingletonClass g :=
    nullSingletonClass_gaussianReal (Real.toNNReal_pos.mpr (sq_pos_of_pos hs)).ne'
  let : NullSingletonClass g₀ :=
    nullSingletonClass_gaussianReal (Real.toNNReal_pos.mpr hσ2).ne'
  have hsg := mutuallySingular_dirac (0 : ℝ) g
  have hsp := mutuallySingular_dirac (0 : ℝ) g₀
  have hprior : c • Measure.dirac (0 : ℝ) ⟂ₘ d • g₀ :=
    ((hsp.smul c).symm.smul d).symm
  have hac₁ : a • Measure.dirac (0 : ℝ) ≪ c • Measure.dirac (0 : ℝ) :=
    (Measure.AbsolutelyContinuous.rfl.smul_right hc).smul_left a
  have hac₂ : b • g ≪ d • g₀ := (hgac.smul_right hd).smul_left b
  have hac : q ≪ p := hac₁.add hac₂
  have hllr₁ : llr q p =ᵐ[Measure.dirac (0 : ℝ)] fun _ => Real.log (ψ / p₀) := by
    have h := component_llr (a • Measure.dirac (0 : ℝ)) (b • g)
      (c • Measure.dirac (0 : ℝ)) (d • g₀) hac₁
      (((hsg.symm.smul b).symm.smul c).symm) hprior
    have hw := weighted_llr (Measure.dirac (0 : ℝ)) (Measure.dirac (0 : ℝ))
      Measure.AbsolutelyContinuous.rfl ψ p₀ hψ_pos hp₀_pos
    filter_upwards [(Measure.absolutelyContinuous_smul ha).ae_le h,
      hw, llr_self (Measure.dirac (0 : ℝ))] with x hx hwx hself
    rw [hx, hwx, hself]
    simp
  have hllr₂ : llr q p =ᵐ[g] fun x => llr g g₀ x + Real.log ((1 - ψ) / (1 - p₀)) := by
    have h := component_llr (b • g) (a • Measure.dirac (0 : ℝ))
      (d • g₀) (c • Measure.dirac (0 : ℝ)) hac₂
      (((hsp.smul a).symm.smul d).symm) hprior.symm
    have hw := weighted_llr g g₀ hgac (1 - ψ) (1 - p₀) hψc hpc
    have hcomm : llr q p = llr (b • g + a • Measure.dirac (0 : ℝ))
        (d • g₀ + c • Measure.dirac (0 : ℝ)) := by
      dsimp [q, p]
      rw [add_comm (a • Measure.dirac (0 : ℝ)), add_comm (c • Measure.dirac (0 : ℝ))]
    rw [hcomm]
    filter_upwards [(Measure.absolutelyContinuous_smul hb).ae_le h, hw] with x hx hwx
    exact hx.trans hwx
  have hint₁ : Integrable (llr q p) (Measure.dirac (0 : ℝ)) :=
    (integrable_congr hllr₁).mpr (integrable_const _)
  have hint₂ : Integrable (llr q p) g :=
    (integrable_congr hllr₂).mpr (hgint.add (integrable_const _))
  have hint : Integrable (llr q p) q :=
    (hint₁.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hint₂.smul_measure ENNReal.ofReal_ne_top)
  have hsq : Integrable (fun x : ℝ => x ^ 2) q :=
    ((integrable_dirac (f := fun x : ℝ => x ^ 2) (a := 0) (by simp)).smul_measure
      ENNReal.ofReal_ne_top).add_measure
      ((memLp_id_gaussianReal 2).integrable_sq.smul_measure ENNReal.ofReal_ne_top)
  refine ⟨⟨inferInstance, hsq, hac, hint⟩, klDiv_ne_top hac hint, ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp)]
  change (∫ x, llr q p x ∂(a • Measure.dirac (0 : ℝ) + b • g)) = _
  rw [integral_add_measure (hint₁.smul_measure ENNReal.ofReal_ne_top)
    (hint₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_congr_ae hllr₁, integral_congr_ae hllr₂,
    integral_add hgint (integrable_const _)]
  simp only [integral_const, probReal_univ, smul_eq_mul]
  rw [← toReal_klDiv_of_measure_eq hgac (by simp), hgkl]
  simp only [ENNReal.toReal_ofReal hψ_pos.le, ENNReal.toReal_ofReal hψc.le]
  unfold spikeAndSlabKL
  ring

/-- **Spike-and-slab variational KL and ELBO for genome-wide Gaussian regression.**
For covariate-adjusted phenotype `y` and genotype matrix `X`, assume `0 < p₀ < 1`, `0 < σ2`,
`0 < σe2`, and for every `j`, `0 < ψⱼ < 1` and `0 < sⱼ`. The prior is `p₀ δ₀ + (1 - p₀) N(0, σ2)`
(spike probability `p₀`, slab variance `σ2`), and `q` is the product of the factors
`ψⱼ δ₀ + (1 - ψⱼ) N(μⱼ, sⱼ²)`. Each factor is admissible and its finite KL divergence
is the Bernoulli spike-weight divergence plus the slab weight times the Gaussian
divergence. Consequently, the existing mean-field `elbo` equals the negative expected
residual sum of squares divided by `2 * σe2`, the Gaussian normalization term, and
the negative sum of these coordinate divergences.

Admissibility and explicit KL finiteness prevent `ENNReal.toReal` from masking an
infinite divergence. The source's minibatch Monte Carlo objective is an approximation;
no equality for arbitrary finite samples or stochastic-optimizer convergence is asserted.

Source: H. Loya, G. Kalantzis, F. Cooper and P. F. Palamara,
"A scalable variational inference approach for increased mixed-model association power",
Nature Genetics (2025), Methods, equations (1)–(4),
https://doi.org/10.1038/s41588-024-02044-7. -/
public theorem kl_elbo_eq (N M : ℕ) (X : Matrix (Fin N) (Fin M) ℝ)
    (y : Fin N → ℝ) (p₀ σ2 σe2 : ℝ) (ψ μ s : Fin M → ℝ)
    (hp₀_pos : 0 < p₀) (hp₀_lt_one : p₀ < 1)
    (hσ2 : 0 < σ2) (hσe2 : 0 < σe2)
    (hψ_pos : ∀ j, 0 < ψ j) (hψ_lt_one : ∀ j, ψ j < 1)
    (hs : ∀ j, 0 < s j) :
    let π := mixturePrior (Real.toNNReal (1 - p₀)) (Real.toNNReal σ2) 0
    let q := fun j => spikeAndSlabFactor (ψ j) (μ j) (s j)
    (∀ j, IsAdmissible π (q j) ∧ klDiv (q j) π ≠ ∞ ∧
      (klDiv (q j) π).toReal = spikeAndSlabKL p₀ σ2 (ψ j) (μ j) (s j)) ∧
    elbo X y σe2 π q =
      -(∫ β : Fin M → ℝ, ∑ i, (y i - ∑ j, X i j * β j) ^ 2 ∂(Measure.pi q)) /
          (2 * σe2) -
        (N : ℝ) / 2 * Real.log (2 * Real.pi * σe2) -
        ∑ j, spikeAndSlabKL p₀ σ2 (ψ j) (μ j) (s j)
    := by
  dsimp only
  let π := mixturePrior (Real.toNNReal (1 - p₀)) (Real.toNNReal σ2) 0
  let q := fun j => spikeAndSlabFactor (ψ j) (μ j) (s j)
  have h : ∀ j, IsAdmissible π (q j) ∧ klDiv (q j) π ≠ ∞ ∧
      (klDiv (q j) π).toReal = spikeAndSlabKL p₀ σ2 (ψ j) (μ j) (s j) := fun j =>
    factor_kl p₀ σ2 (ψ j) (μ j) (s j) hp₀_pos hp₀_lt_one hσ2
      (hψ_pos j) (hψ_lt_one j) (hs j)
  refine ⟨h, ?_⟩
  let : ∀ j, IsProbabilityMeasure (q j) := fun j => (h j).1.isProbabilityMeasure
  have hrss := integral_rss_pi X y q (fun j => (h j).1.integrable_sq)
  have hkl : (∑ j, (klDiv (q j) π).toReal) =
      ∑ j, spikeAndSlabKL p₀ σ2 (ψ j) (μ j) (s j) :=
    Finset.sum_congr rfl fun j _ => (h j).2.2
  change elbo X y σe2 π q = _
  rw [elbo, ← hrss, hkl]
  field_simp [hσe2.ne']
  ring

end WantedExt.Biology.SpikeAndSlabELBOWanted
