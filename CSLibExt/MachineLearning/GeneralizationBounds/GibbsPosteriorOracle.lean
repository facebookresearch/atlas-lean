/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import CSLibExt.MachineLearning.GeneralizationBounds.PACBayes

/-!
# Oracle inequalities for the Gibbs posterior

For jointly measurable losses in `[0, 1]`, probability prior and data measures, and positive
sample size, temperature and confidence parameters, the Gibbs posterior satisfies uniform
and fixed-comparator oracle inequalities. The proof combines the Gibbs variational principle
with two PAC-Bayes bounds for complementary losses and an outer-measure union bound.

Sources: P. Alquier, "User-friendly Introduction to PAC-Bayes Bounds", *Foundations and Trends
in Machine Learning* (2024), https://arxiv.org/abs/2110.11216; O. Catoni, *PAC-Bayesian
Supervised Classification: The Thermodynamics of Statistical Learning*, IMS (2007).
-/

@[expose] public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace MathlibExt.Probability.PACBayes

open MathlibExt.InformationTheory.DonskerVaradhan

private lemma gibbs_admissible_optimal
    {Θ 𝒵 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒵]
    (P : Measure Θ) [IsProbabilityMeasure P]
    {ℓ : Θ → 𝒵 → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ θ z, ℓ θ z ∈ Set.Icc 0 1) {m : ℕ} (hm : 0 < m)
    {lam : ℝ} (hlam : 0 < lam) (S : Fin m → 𝒵) :
    let r := fun θ => (m : ℝ)⁻¹ * ∑ i, ℓ θ (S i)
    let G := P.tilted (fun θ => -lam * r θ)
    IsProbabilityMeasure G ∧ klDiv G P ≠ ⊤ ∧
      ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
        (∫ θ, r θ ∂G) + (klDiv G P).toReal / lam ≤
          (∫ θ, r θ ∂Q) + (klDiv Q P).toReal / lam := by
  dsimp only
  let r := fun θ => (m : ℝ)⁻¹ * ∑ i, ℓ θ (S i)
  have hr : Measurable r := measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    hℓ.comp (measurable_id.prodMk measurable_const))
  have hf : Measurable (fun θ => -lam * r θ) := measurable_const.mul hr
  have hb : ∀ θ, |-lam * r θ| ≤ lam := by
    intro θ
    have h := empiricalRisk_mem_Icc hℓ01 hm θ S
    rw [abs_mul, abs_neg, abs_of_pos hlam, abs_of_nonneg h.1]
    simpa using mul_le_mul_of_nonneg_left h.2 hlam.le
  have hG := isProbabilityMeasure_tilted (integrable_of_bounded (μ := P) hf hb).2
  have hKL := toReal_klDiv_tilted (ν := P) hf hb
  refine ⟨hG, hKL.1, ?_⟩
  intro Q hQ hQP
  have hv := (isGreatest_integral_sub_klDiv (ν := P) hf hb).2
    ⟨Q, hQ, hQP, rfl⟩
  rw [integral_const_mul] at hv
  rw [integral_const_mul] at hKL
  have hmul : lam * ((∫ θ, r θ ∂(P.tilted (fun θ => -lam * r θ))) +
      (klDiv (P.tilted (fun θ => -lam * r θ)) P).toReal / lam) ≤
      lam * ((∫ θ, r θ ∂Q) + (klDiv Q P).toReal / lam) := by
    rw [mul_add, mul_add, mul_div_cancel₀ _ hlam.ne', mul_div_cancel₀ _ hlam.ne']
    linarith [hKL.2]
  exact (mul_le_mul_iff_right₀ hlam).mp hmul

private lemma reverse_catoni
    {Θ 𝒵 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒵]
    (P : Measure Θ) [IsProbabilityMeasure P] (D : Measure 𝒵) [IsProbabilityMeasure D]
    {ℓ : Θ → 𝒵 → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ θ z, ℓ θ z ∈ Set.Icc 0 1) {m : ℕ} (hm : 0 < m)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m => D)
      {S | ¬ ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
        ∫ θ, ((m : ℝ)⁻¹ * ∑ i, ℓ θ (S i)) ∂Q ≤ ∫ θ, (∫ z, ℓ θ z ∂D) ∂Q
          + lam / (8 * m) + ((klDiv Q P).toReal + Real.log (1 / δ)) / lam}
      ≤ ENNReal.ofReal δ := by
  have hc : Measurable (Function.uncurry (fun θ z => 1 - ℓ θ z)) :=
    measurable_const.sub hℓ
  have hc01 : ∀ θ z, 1 - ℓ θ z ∈ Set.Icc 0 1 := by
    intro θ z
    constructor <;> linarith [(hℓ01 θ z).1, (hℓ01 θ z).2]
  have h := catoni_pacBayes P D hc hc01 hm hlam hδ
  refine (measure_mono ?_).trans h
  intro S hS hgood
  apply hS
  intro Q hQ hQP
  have := hQ
  have htail := hgood Q hQ hQP
  have hR : Measurable fun θ => ∫ z, ℓ θ z ∂D :=
    (hℓ.stronglyMeasurable.integral_prod_right' (ν := D)).measurable
  have hr : Measurable fun θ => (m : ℝ)⁻¹ * ∑ i, ℓ θ (S i) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      hℓ.comp (measurable_id.prodMk measurable_const))
  have hRi : Integrable (fun θ => ∫ z, ℓ θ z ∂D) Q :=
    (integrable_of_bounded hR fun θ => by
      have h := risk_mem_Icc D hℓ hℓ01 θ
      simpa [abs_of_nonneg h.1] using h.2).1
  have hri : Integrable (fun θ => (m : ℝ)⁻¹ * ∑ i, ℓ θ (S i)) Q :=
    (integrable_of_bounded hr fun θ => by
      have h := empiricalRisk_mem_Icc hℓ01 hm θ S
      simpa [abs_of_nonneg h.1] using h.2).1
  have eR : (fun θ => ∫ z, (1 - ℓ θ z) ∂D) = fun θ => 1 - ∫ z, ℓ θ z ∂D := by
    funext θ
    have hi : Integrable (ℓ θ) D := (integrable_of_bounded
      (hℓ.comp (measurable_const.prodMk measurable_id)) fun z => by
        simpa [abs_of_nonneg (hℓ01 θ z).1] using (hℓ01 θ z).2).1
    rw [integral_sub (integrable_const _) hi]
    simp
  have er : (fun θ => (m : ℝ)⁻¹ * ∑ i, (1 - ℓ θ (S i))) =
      fun θ => 1 - (m : ℝ)⁻¹ * ∑ i, ℓ θ (S i) := by
    funext θ
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hm' : (m : ℝ) ≠ 0 := by positivity
    field_simp
  rw [eR, er, integral_sub (integrable_const _) hRi,
    integral_sub (integrable_const _) hri] at htail
  simp only [integral_const, probReal_univ, one_smul, one_pow, mul_one] at htail
  linarith

/-- **Oracle inequalities for the Gibbs posterior.** For a jointly measurable loss in `[0, 1]`,
a prior probability measure `P`, a data probability measure `D`, and an independent sample of
size `m > 0`, let `R` be the population risk and let `Qhat S` be the Gibbs posterior with density
proportional to `exp (-lam * empiricalRisk S)` relative to `P`. For `lam > 0` and `δ > 0`,
with probability at least `1 - δ`, simultaneously for every probability measure `Q` with finite
`KL(Q ‖ P)`, its population risk satisfies
`E_Qhat R ≤ E_Q R + 2 * KL(Q ‖ P) / lam + lam / (4 * m) + 2 * log (2 / δ) / lam`.
For each comparator `Q` fixed before sampling, the coefficient of `KL(Q ‖ P)` improves to `1`;
the exceptional event in this refinement may depend on `Q`.

Both confidence statements bound the outer measure of the failure event, so no measurability
of the event quantified over all comparators is assumed. The probability assumption on `D`
makes explicit the sampling law implicit in the population-risk notation.

Sources: P. Alquier, "User-friendly Introduction to PAC-Bayes Bounds", *Foundations and Trends
in Machine Learning* (2024), https://arxiv.org/abs/2110.11216; O. Catoni, *PAC-Bayesian
Supervised Classification: The Thermodynamics of Statistical Learning*, IMS (2007).
The prerequisites are `isGreatest_integral_sub_klDiv` and `catoni_pacBayes`. -/
public theorem gibbsPosterior_oracle_inequalities
    {Θ 𝒵 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒵]
    (P : Measure Θ) [IsProbabilityMeasure P] (D : Measure 𝒵) [IsProbabilityMeasure D]
    {ℓ : Θ → 𝒵 → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ θ z, ℓ θ z ∈ Set.Icc 0 1) {m : ℕ} (hm : 0 < m)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    let R : Θ → ℝ := fun θ => ∫ z, ℓ θ z ∂D
    let Qhat : (Fin m → 𝒵) → Measure Θ := fun S =>
      P.tilted (fun θ => -lam * ((m : ℝ)⁻¹ * ∑ i, ℓ θ (S i)))
    ((Measure.pi fun _ : Fin m => D)
      {S | ¬ ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
        ∫ θ, R θ ∂(Qhat S) ≤ ∫ θ, R θ ∂Q + 2 * (klDiv Q P).toReal / lam
          + lam / (4 * m) + 2 * Real.log (2 / δ) / lam} ≤ ENNReal.ofReal δ) ∧
    (∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
      (Measure.pi fun _ : Fin m => D)
        {S | ¬ (∫ θ, R θ ∂(Qhat S) ≤ ∫ θ, R θ ∂Q + (klDiv Q P).toReal / lam
          + lam / (4 * m) + 2 * Real.log (2 / δ) / lam)} ≤ ENNReal.ofReal δ)
    := by
  dsimp only
  let R := fun θ => ∫ z, ℓ θ z ∂D
  let r := fun (S : Fin m → 𝒵) θ => (m : ℝ)⁻¹ * ∑ i, ℓ θ (S i)
  let G := fun S => P.tilted (fun θ => -lam * r S θ)
  let μ := Measure.pi fun _ : Fin m => D
  let a := lam / (8 * m)
  let b := Real.log (2 / δ)
  let U := fun S => ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
    ∫ θ, R θ ∂Q ≤ ∫ θ, r S θ ∂Q + a + ((klDiv Q P).toReal + b) / lam
  let L := fun A S => ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q A ≠ ⊤ →
    ∫ θ, r S θ ∂Q ≤ ∫ θ, R θ ∂Q + a + ((klDiv Q A).toReal + b) / lam
  have hd : 0 < δ / 2 := by positivity
  have he : 1 / (δ / 2) = 2 / δ := by ring
  have hu : μ {S | ¬ U S} ≤ ENNReal.ofReal (δ / 2) := by
    simpa only [one_pow, mul_one, he] using catoni_pacBayes P D hℓ hℓ01 hm hlam hd
  have hl (A : Measure Θ) [IsProbabilityMeasure A] :
      μ {S | ¬ L A S} ≤ ENNReal.ofReal (δ / 2) := by
    simpa only [he] using reverse_catoni A D hℓ hℓ01 hm hlam hd
  have hunion (A : Measure Θ) [IsProbabilityMeasure A] :
      μ ({S | ¬ U S} ∪ {S | ¬ L A S}) ≤ ENNReal.ofReal δ := by
    calc μ ({S | ¬ U S} ∪ {S | ¬ L A S})
        ≤ μ {S | ¬ U S} + μ {S | ¬ L A S} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hu (hl A)
      _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add hd.le hd.le]; congr 1; ring
  have key (S : Fin m → 𝒵) (Q : Measure Θ) (hQ : IsProbabilityMeasure Q)
      (hQP : klDiv Q P ≠ ⊤) (hU : U S) :
      ∫ θ, R θ ∂(G S) ≤ ∫ θ, r S θ ∂Q + (klDiv Q P).toReal / lam + a + b / lam := by
    obtain ⟨hG, hGP, hopt⟩ := gibbs_admissible_optimal P hℓ hℓ01 hm hlam S
    have hupper := hU (G S) hG hGP
    have hmin := hopt Q hQ hQP
    rw [add_div] at hupper
    linarith
  constructor
  · refine (measure_mono ?_).trans (hunion P)
    intro S hS
    by_contra hn
    have hg : U S ∧ L P S := by simpa only [Set.mem_union, Set.mem_ofPred_eq,
      not_or, not_not] using hn
    apply hS
    intro Q hQ hQP
    have h1 := key S Q hQ hQP hg.1
    have h2 := hg.2 Q hQ hQP
    rw [add_div] at h2
    have e : 2 * a = lam / (4 * m) := by dsimp only [a]; ring
    change ∫ θ, R θ ∂(G S) ≤ ∫ θ, R θ ∂Q + 2 * (klDiv Q P).toReal / lam
      + lam / (4 * m) + 2 * b / lam
    rw [← e]
    simp only [mul_div_assoc]
    linarith
  · intro Q hQ hQP
    have := hQ
    refine (measure_mono ?_).trans (hunion Q)
    intro S hS
    by_contra hn
    have hg : U S ∧ L Q S := by simpa only [Set.mem_union, Set.mem_ofPred_eq,
      not_or, not_not] using hn
    apply hS
    have h1 := key S Q hQ hQP hg.1
    have h2 := hg.2 Q hQ (by simp)
    simp only [klDiv_self, ENNReal.toReal_zero, zero_add] at h2
    have e : 2 * a = lam / (4 * m) := by dsimp only [a]; ring
    change ∫ θ, R θ ∂(G S) ≤ ∫ θ, R θ ∂Q + (klDiv Q P).toReal / lam
      + lam / (4 * m) + 2 * b / lam
    rw [← e]
    simp only [mul_div_assoc]
    linarith

end MathlibExt.Probability.PACBayes

end
