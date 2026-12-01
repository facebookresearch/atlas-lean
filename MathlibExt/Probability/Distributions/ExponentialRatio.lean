/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import MathlibExt.Probability.Distributions.Gamma
import Mathlib.MeasureTheory.Integral.Pi

/-!
# One exponential divided by a sum of independent exponentials

For `i + 1` independent unit exponentials, the first coordinate divided by their sum
has distribution `Beta(1,i)` if `i > 0` and is one almost surely if `i = 0`.
Conditioning on the remaining coordinates turns the survival probability into a product of
Laplace transforms. The proof identifies the full pushforward, including both endpoints.

An application is equation (10) of I. Bozic, J. M. Gerold and M. A. Nowak,
“Quantifying Clonal and Subclonal Passenger Mutations in Cancer Evolution”, PLoS Comput. Biol.
12 (2016), e1004731, <https://doi.org/10.1371/journal.pcbi.1004731>.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory

private lemma exp_one_pos_ae : ∀ᵐ x ∂expMeasure 1, 0 < x := by
  let := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have h : (expMeasure 1).real (Iic 0) = 0 := by
    rw [← cdf_eq_real, cdf_expMeasure_eq zero_lt_one]
    simp
  rw [ae_iff]
  simpa only [not_lt, Iic_def] using (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h

private lemma exp_one_tail {s : ℝ} (hs : 0 ≤ s) :
    (expMeasure 1).real (Ioi s) = Real.exp (-s) := by
  let := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    cdf_expMeasure_eq zero_lt_one, ite_eq_left hs, one_mul, sub_sub_cancel]

private lemma exp_one_laplace {k : ℝ} (hk : 0 ≤ k) :
    ∫ x, Real.exp (-k * x) ∂expMeasure 1 = 1 / (1 + k) := by
  change mgf id (gammaMeasure 1 1) (-k) = _
  rw [mgf_gammaMeasure_of_lt zero_lt_one zero_lt_one (by linarith), Real.rpow_one, sub_neg_eq_add]

private lemma prod_ratio_tail (i : ℕ) {α : ℝ} (ha : α ∈ Ico 0 1) :
    ((expMeasure 1).prod (Measure.pi fun _ : Fin i ↦ expMeasure 1)).real
      {p : ℝ × (Fin i → ℝ) | α < p.1 / (p.1 + ∑ j, p.2 j)} = (1 - α) ^ i := by
  let := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let ν := Measure.pi fun _ : Fin i ↦ expMeasure 1
  let k := α / (1 - α)
  have h1 := sub_pos.mpr ha.2
  have hk : 0 ≤ k := div_nonneg ha.1 h1.le
  let A := {p : ℝ × (Fin i → ℝ) | α < p.1 / (p.1 + ∑ j, p.2 j)}
  have hm : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  rw [measureReal_def, Measure.prod_apply_symm hm,
    ← integral_toReal (measurable_measure_prodMk_right hm).aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
  have hsum : ∀ᵐ y ∂ν, 0 ≤ ∑ j, y j := by
    have hall : ∀ᵐ y ∂ν, ∀ j, 0 < y j := ae_all_iff.mpr fun j ↦
      (measurePreserving_eval (fun _ : Fin i ↦ expMeasure 1) j).quasiMeasurePreserving.ae
        exp_one_pos_ae
    filter_upwards [hall] with y hy using Finset.sum_nonneg fun j _ ↦ (hy j).le
  calc
    _ = ∫ y, ∏ j, Real.exp (-k * y j) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hsum] with y hy
      change (expMeasure 1).real ((fun x ↦ (x, y)) ⁻¹' A) = _
      rw [← Real.exp_sum, ← Finset.mul_sum, neg_mul, ← exp_one_tail (mul_nonneg hk hy)]
      apply measureReal_congr
      filter_upwards [exp_one_pos_ae] with x hx
      change (α < x / (x + ∑ j, y j)) ↔ k * (∑ j, y j) < x
      rw [lt_div_iff₀ (by linarith), show k * (∑ j, y j) = (α * ∑ j, y j) / (1 - α) by
        unfold k; ring, div_lt_iff₀ h1]
      constructor <;> intro h <;> linarith
    _ = _ := by
      rw [integral_fintype_prod_eq_pow (fun x ↦ Real.exp (-k * x)), exp_one_laplace hk,
        Fintype.card_fin]
      congr 1
      dsimp [k]
      field_simp
      ring

/-- On `[0,1)` the CDF of the first exponential's share is `1 - (1 - α)^i`, including `i = 0`. -/
theorem exponential_ratio_cdf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {i : ℕ} {V : Fin (i + 1) → Ω → ℝ} (hm : ∀ j, Measurable (V j))
    (hV : ∀ j, HasLaw (V j) (expMeasure 1) μ) (hi : iIndepFun V μ) {α : ℝ}
    (ha : α ∈ Ico 0 1) : μ.real {ω | V 0 ω / (V 0 ω + ∑ j : Fin i, V j.succ ω) ≤ α} =
      1 - (1 - α) ^ i := by
  let := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let S := {p : ℝ × (Fin i → ℝ) | α < p.1 / (p.1 + ∑ j, p.2 j)}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (i + 1) ↦ ℝ) 0
  let f (ω : Ω) (j : Fin (i + 1)) := V j ω
  have hf : Measurable f := Measurable.of_eval hm
  have hp : μ.map f = Measure.pi fun _ ↦ expMeasure 1 := by
    rw [hi.map_fun_eq_pi_map (fun j ↦ (hm j).aemeasurable)]
    simp_rw [fun j ↦ (hV j).map_eq]
  have h := prod_ratio_tail i ha
  change ((expMeasure 1).prod _).real S = _ at h
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (i + 1) ↦ expMeasure 1) 0
  rw [measureReal_def, ← he.measure_preimage hS.nullMeasurableSet, ← hp] at h
  change (μ.map f).real (e ⁻¹' S) = _ at h
  rw [map_measureReal_apply hf (e.measurable hS)] at h
  have hT : μ.real {ω | α < V 0 ω / (V 0 ω + ∑ j : Fin i, V j.succ ω)} = (1 - α) ^ i := by
    change μ.real {ω | α < V 0 ω / (V 0 ω + ∑ j : Fin i, V (Fin.succAbove 0 j) ω)} = _ at h
    simpa only [Fin.zero_succAbove] using h
  rw [← hT, ← probReal_compl_eq_one_sub (measurableSet_lt measurable_const (by fun_prop))]
  congr 1
  ext
  simp

/-- Lebesgue density of `Beta(1,i)` for `i > 0`, written with an ordinary natural power. -/
theorem betaMeasure_one_nat_eq_withDensity {i : ℕ} (hi : 0 < i) :
    betaMeasure 1 i = (volume.restrict (Ioc 0 1)).withDensity
      (fun x ↦ ENNReal.ofReal ((i : ℝ) * (1 - x) ^ (i - 1))) := by
  have hr : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  have hb : 1 / beta 1 i = i := by
    rw [beta, add_comm, Real.Gamma_add_one hr.ne', Real.Gamma_one, one_mul]
    field_simp [(Real.Gamma_pos_of_pos hr).ne']
  rw [betaMeasure, ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1)),
    ← withDensity_indicator measurableSet_Ioo]
  apply withDensity_congr_ae
  apply ae_of_all
  intro x
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hx, betaPDF_of_pos_lt_one hx.1 hx.2, hb]
    simp [← Real.rpow_natCast, Nat.cast_sub (show 1 ≤ i from hi)]
  · simp [betaPDF, betaPDFReal, show ¬(0 < x ∧ x < 1) from hx]

/-- The `Beta(1,i)` probabilities of lower rays with endpoints in the closed unit interval. -/
theorem betaMeasure_one_nat_Iic {i : ℕ} (hi : 0 < i) {a : ℝ} (ha : a ∈ Icc 0 1) :
    (betaMeasure 1 i).real (Iic a) = 1 - (1 - a) ^ i := by
  have hr : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  let f (x : ℝ) := (i : ℝ) * (1 - x) ^ (i - 1)
  have hμ : betaMeasure 1 i = (volume.restrict (Ioc 0 1)).withDensity
      (fun x ↦ ENNReal.ofReal (f x)) := betaMeasure_one_nat_eq_withDensity hi
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 - (1 - t) ^ i) (f x) x := by
    convert ((((hasDerivAt_id x).const_sub 1).pow i).const_sub 1) using 1 <;> simp [f]
  have hf : ∀ᵐ x ∂volume.restrict (Ioc 0 a), 0 ≤ f x := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact mul_nonneg hr.le (pow_nonneg (sub_nonneg.mpr (hx.2.trans ha.2)) _)
  rw [measureReal_def, hμ, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_of_le ha.2,
    ← ofReal_integral_eq_lintegral_ofReal (hc.continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self) hf, ENNReal.toReal_ofReal (integral_nonneg_of_ae hf),
    ← intervalIntegral.integral_of_le ha.1, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hd x) (hc.intervalIntegrable ..)]
  simp

/-- The first of `i+1` independent unit exponential variables, divided by their sum,
has distribution `Beta(1,i)` when `i > 0`. -/
theorem hasLaw_exponential_ratio {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {i : ℕ} (hi : 0 < i) {V : Fin (i + 1) → Ω → ℝ}
    (hm : ∀ j, Measurable (V j)) (hV : ∀ j, HasLaw (V j) (expMeasure 1) μ)
    (hind : iIndepFun V μ) :
    HasLaw (fun ω ↦ V 0 ω / (V 0 ω + ∑ j : Fin i, V j.succ ω)) (betaMeasure 1 i) μ := by
  let X (ω : Ω) := V 0 ω / (V 0 ω + ∑ j : Fin i, V j.succ ω)
  have hX : Measurable X := by dsimp [X]; fun_prop
  let := isProbabilityMeasureBeta zero_lt_one (Nat.cast_pos.mpr hi)
  have hc {a : ℝ} (ha : a ∈ Ico 0 1) :
      (μ.map X).real (Iic a) = (betaMeasure 1 i).real (Iic a) := by
    rw [map_measureReal_apply hX measurableSet_Iic, betaMeasure_one_nat_Iic hi ⟨ha.1, ha.2.le⟩]
    exact exponential_ratio_cdf hm hV hind ha
  refine ⟨hX.aemeasurable, Measure.ext_of_Iic _ _ fun a ↦ (measureReal_eq_measureReal_iff ..).mp ?_⟩
  rcases lt_or_ge a 0 with ha | ha
  · have hf : (betaMeasure 1 i).real (Iic 0) = 0 := by
      simp [betaMeasure_one_nat_Iic hi (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)]
    have hx := hc (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl, zero_lt_one⟩)
    have hsub := Iic_subset_Iic.mpr ha.le
    rw [measureReal_mono_null hsub (hx.trans hf), measureReal_mono_null hsub hf]
  rcases lt_or_ge a 1 with ha' | ha'
  · exact hc ⟨ha, ha'⟩
  · have hpos : ∀ᵐ ω ∂μ, ∀ j, 0 < V j ω := ae_all_iff.mpr fun j ↦
        ((hV j).measurePreserving (hm j)).quasiMeasurePreserving.ae exp_one_pos_ae
    have hfull : X ⁻¹' Iic a =ᵐ[μ] univ := by
      filter_upwards [hpos] with ω hω
      have hs : 0 ≤ ∑ j : Fin i, V j.succ ω := Finset.sum_nonneg fun j _ ↦ (hω j.succ).le
      have h := (div_le_one (add_pos_of_pos_of_nonneg (hω 0) hs)).mpr (le_add_of_nonneg_right hs)
      exact ⟨fun _ ↦ mem_univ _, fun _ ↦ h.trans ha'⟩
    rw [map_measureReal_apply hX measurableSet_Iic, measureReal_congr hfull, probReal_univ]
    have hb : (betaMeasure 1 i).real (Iic 1) = 1 := by
      simp [betaMeasure_one_nat_Iic hi (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩), hi.ne']
    exact le_antisymm (hb.symm.trans_le (measureReal_mono (Iic_subset_Iic.mpr ha')))
      measureReal_le_one

end ProbabilityTheory
