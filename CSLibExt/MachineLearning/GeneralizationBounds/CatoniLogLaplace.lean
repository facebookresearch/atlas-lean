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
# Catoni's log-Laplace PAC-Bayes bound

The definitions `MathlibExt.Probability.PACBayes.catoniPotential` and
`MathlibExt.Probability.PACBayes.catoniInverse` give the log-Laplace potential and its inverse.

## Main results

* `MathlibExt.Probability.PACBayes.catoni_pacBayes_logLaplace` gives the analytic properties
  and the two uniform posterior risk guarantees.

## Source

O. Catoni, "PAC-Bayesian Supervised Classification: The Thermodynamics of Statistical Learning",
Institute of Mathematical Statistics, 2007.
-/

@[expose] public section

open MeasureTheory Set InformationTheory
open scoped ENNReal

namespace MathlibExt.Probability.PACBayes

/-- For real `c,p`, Catoni's log-Laplace potential is `-log(1 - p*(1 - exp(-c)))/c`, used for
`c > 0` and `p ∈ [0,1]`. Division by zero returns zero. -/
noncomputable def catoniPotential (c p : ℝ) : ℝ :=
  -Real.log (1 - p * (1 - Real.exp (-c))) / c

/-- For real `c,y`, Catoni's inverse expression is `(1 - exp(-c*y))/(1 - exp(-c))`. Division by zero
returns zero. -/
noncomputable def catoniInverse (c y : ℝ) : ℝ :=
  (1 - Real.exp (-c * y)) / (1 - Real.exp (-c))

private lemma denominator_pos {c : ℝ} (hc : 0 < c) : 0 < 1 - Real.exp (-c) := by
  have := Real.exp_lt_exp.mpr (neg_neg_of_pos hc)
  simpa using this

private lemma argument_pos {c p : ℝ} (hc : 0 < c) (hp : p ∈ Icc 0 1) :
    0 < 1 - p * (1 - Real.exp (-c)) := by
  have hd := denominator_pos hc
  nlinarith [Real.exp_pos (-c), mul_le_mul_of_nonneg_right hp.2 hd.le]

private lemma potential_zero (c : ℝ) : catoniPotential c 0 = 0 := by
  simp [catoniPotential]

private lemma potential_one {c : ℝ} (hc : 0 < c) : catoniPotential c 1 = 1 := by
  simp [catoniPotential, hc.ne']

private lemma potential_convex {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ (Icc 0 1) (catoniPotential c) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro p hp q hq a b ha hb hab
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (argument_pos hc hp)
    (argument_pos hc hq) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have he : a * (1 - p * (1 - Real.exp (-c))) +
      b * (1 - q * (1 - Real.exp (-c))) =
      1 - (a * p + b * q) * (1 - Real.exp (-c)) := by
    nlinarith
  rw [he] at h
  unfold catoniPotential
  apply (div_le_iff₀ hc).2
  have he' : (a * (-Real.log (1 - p * (1 - Real.exp (-c))) / c) +
      b * (-Real.log (1 - q * (1 - Real.exp (-c))) / c)) * c =
      -(a * Real.log (1 - p * (1 - Real.exp (-c))) +
      b * Real.log (1 - q * (1 - Real.exp (-c)))) := by
    field_simp
    ring
  rw [he']
  linarith

private lemma potential_strictMono {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (catoniPotential c) (Icc 0 1) := by
  intro p hp q hq hpq
  have harg : 1 - q * (1 - Real.exp (-c)) < 1 - p * (1 - Real.exp (-c)) := by
    nlinarith [mul_lt_mul_of_pos_right hpq (denominator_pos hc)]
  have hlog := Real.log_lt_log (argument_pos hc hq) harg
  exact (div_lt_div_iff_of_pos_right hc).2 (neg_lt_neg hlog)

private lemma potential_le {c : ℝ} (hc : 0 < c) {p : ℝ} (hp : p ∈ Icc 0 1) :
    catoniPotential c p ≤ p := by
  have h := (potential_convex hc).2 (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (show 0 ≤ 1 - p by linarith [hp.2]) hp.1
    (show 1 - p + p = 1 by ring)
  simpa [smul_eq_mul, potential_zero, potential_one hc] using h

private lemma potential_mapsTo {c : ℝ} (hc : 0 < c) :
    MapsTo (catoniPotential c) (Icc 0 1) (Icc 0 1) := by
  intro p hp
  refine ⟨?_, (potential_le hc hp).trans hp.2⟩
  have h := (potential_strictMono hc).monotoneOn (show (0 : ℝ) ∈ Icc 0 1 by norm_num) hp hp.1
  simpa [potential_zero] using h

private lemma inverse_mapsTo {c : ℝ} (hc : 0 < c) :
    MapsTo (catoniInverse c) (Icc 0 1) (Icc 0 1) := by
  intro y hy
  have hd := denominator_pos hc
  have h1 : Real.exp (-c * y) ≤ 1 := by
    simpa using Real.exp_le_exp.mpr (show -c * y ≤ 0 by nlinarith [hy.1])
  have h2 : Real.exp (-c) ≤ Real.exp (-c * y) :=
    Real.exp_le_exp.mpr (by nlinarith [hy.2])
  exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩

private lemma inverse_potential {c : ℝ} (hc : 0 < c) {p : ℝ} (hp : p ∈ Icc 0 1) :
    catoniInverse c (catoniPotential c p) = p := by
  have harg := argument_pos hc hp
  have hd := (denominator_pos hc).ne'
  have he : -c * catoniPotential c p = Real.log (1 - p * (1 - Real.exp (-c))) := by
    unfold catoniPotential
    field_simp
  unfold catoniInverse
  rw [he, Real.exp_log harg]
  field_simp
  ring

private lemma potential_inverse {c : ℝ} (hc : 0 < c) (y : ℝ) :
    catoniPotential c (catoniInverse c y) = y := by
  have hd := (denominator_pos hc).ne'
  have he : 1 - catoniInverse c y * (1 - Real.exp (-c)) = Real.exp (-c * y) := by
    unfold catoniInverse
    field_simp
    ring
  unfold catoniPotential
  rw [he, Real.log_exp]
  field_simp

private lemma potential_order {c : ℝ} (hc : 0 < c) {p : ℝ} (hp : p ∈ Icc 0 1)
    (y : ℝ) : catoniPotential c p ≤ y ↔ p ≤ catoniInverse c y := by
  unfold catoniPotential catoniInverse
  rw [div_le_iff₀ hc, neg_le, Real.le_log_iff_exp_le (argument_pos hc hp),
    le_div_iff₀ (denominator_pos hc)]
  have he : -(y * c) = -c * y := by ring
  rw [he]
  constructor <;> intro h <;> linarith

private lemma potential_continuous {c : ℝ} (hc : 0 < c) :
    ContinuousOn (catoniPotential c) (Icc 0 1) := by
  apply ContinuousOn.div_const
  apply ContinuousOn.neg
  apply ContinuousOn.log
  · fun_prop
  · intro p hp
    exact (argument_pos hc hp).ne'

open MathlibExt.InformationTheory.DonskerVaradhan in
private lemma single_moment {Z : Type*} [MeasurableSpace Z] (D : Measure Z)
    [IsProbabilityMeasure D] {g : Z → ℝ} (hg : Measurable g)
    (hg01 : ∀ z, g z ∈ Icc 0 1) {c : ℝ} (hc : 0 < c) :
    ∫ z, Real.exp (c * (catoniPotential c (∫ z', g z' ∂D) - g z)) ∂D ≤ 1 := by
  have hE : (∫ z, g z ∂D) ∈ Icc 0 1 :=
    risk_mem_Icc (ℓ := fun _ : Unit => g) D (hg.comp measurable_snd) (fun _ => hg01) ()
  have hint : Integrable g D :=
    (integrable_of_bounded hg (C := 1) fun z => by
      rw [abs_of_nonneg (hg01 z).1]; exact (hg01 z).2).1
  have hm : Measurable fun z => -c * g z := measurable_const.mul hg
  have hb : ∀ z, |-c * g z| ≤ c := fun z => by
    rw [abs_mul, abs_neg, abs_of_pos hc, abs_of_nonneg (hg01 z).1]
    nlinarith [(hg01 z).2]
  have hchord : ∀ z, Real.exp (-c * g z) ≤ 1 - g z * (1 - Real.exp (-c)) := by
    intro z
    have h := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-c))
      (show 0 ≤ 1 - g z by linarith [(hg01 z).2]) (hg01 z).1
      (show 1 - g z + g z = 1 by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
    have he : g z * -c = -c * g z := by ring
    rw [he] at h
    nlinarith
  have hbint : ∫ z, Real.exp (-c * g z) ∂D ≤
      1 - (∫ z, g z ∂D) * (1 - Real.exp (-c)) := by
    have h := integral_mono (integrable_of_bounded hm hb).2
      ((integrable_const (1 : ℝ)).sub (hint.mul_const _)) hchord
    change (∫ x, Real.exp (-c * g x) ∂D) ≤
      ∫ x, 1 - g x * (1 - Real.exp (-c)) ∂D at h
    rw [integral_sub (integrable_const _) (hint.mul_const _), integral_const,
      integral_mul_const] at h
    simpa using h
  have he : c * catoniPotential c (∫ z, g z ∂D) =
      -Real.log (1 - (∫ z, g z ∂D) * (1 - Real.exp (-c))) := by
    unfold catoniPotential
    field_simp
  have he' : Real.exp (c * catoniPotential c (∫ z, g z ∂D)) *
      (1 - (∫ z, g z ∂D) * (1 - Real.exp (-c))) = 1 := by
    rw [he, Real.exp_neg, Real.exp_log (argument_pos hc hE),
      inv_mul_cancel₀ (argument_pos hc hE).ne']
  calc ∫ z, Real.exp (c * (catoniPotential c (∫ z', g z' ∂D) - g z)) ∂D
      = Real.exp (c * catoniPotential c (∫ z, g z ∂D)) *
          ∫ z, Real.exp (-c * g z) ∂D := by
        simp_rw [mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, ← neg_mul]
        rw [integral_const_mul]
    _ ≤ Real.exp (c * catoniPotential c (∫ z, g z ∂D)) *
        (1 - (∫ z, g z ∂D) * (1 - Real.exp (-c))) :=
      mul_le_mul_of_nonneg_left hbint (Real.exp_pos _).le
    _ = 1 := he'

private lemma sample_moment {Z : Type*} [MeasurableSpace Z] (D : Measure Z)
    [IsProbabilityMeasure D] {g : Z → ℝ} (hg : Measurable g)
    (hg01 : ∀ z, g z ∈ Icc 0 1) {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 0 < m) :
    ∫ S, Real.exp ((c * m) * (catoniPotential c (∫ z, g z ∂D) -
      (m : ℝ)⁻¹ * ∑ i, g (S i))) ∂(Measure.pi fun _ : Fin m => D) ≤ 1 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have he : ∀ S : Fin m → Z, Real.exp ((c * m) *
      (catoniPotential c (∫ z, g z ∂D) - (m : ℝ)⁻¹ * ∑ i, g (S i))) =
      ∏ i, Real.exp (c * (catoniPotential c (∫ z, g z ∂D) - g (S i))) := by
    intro S
    rw [← Real.exp_sum]
    congr 1
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  calc ∫ S, Real.exp ((c * m) * (catoniPotential c (∫ z, g z ∂D) -
          (m : ℝ)⁻¹ * ∑ i, g (S i))) ∂(Measure.pi fun _ : Fin m => D)
      = ∏ i : Fin m, ∫ z, Real.exp (c *
          (catoniPotential c (∫ z', g z' ∂D) - g z)) ∂D := by
        simp_rw [he]
        exact integral_fintype_prod_eq_prod (fun _ z =>
          Real.exp (c * (catoniPotential c (∫ z, g z ∂D) - g z)))
    _ ≤ ∏ _i : Fin m, (1 : ℝ) := Finset.prod_le_prod₀
      (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le)
      (fun _ _ => single_moment D hg hg01 hc)
    _ = 1 := by simp

open MathlibExt.InformationTheory.DonskerVaradhan in
private lemma posterior_tail {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (μ : Measure Ω) (P : Measure Θ) [IsProbabilityMeasure P] {F : Ω → Θ → ℝ}
    (hF : Measurable (Function.uncurry F)) {C : ℝ} (hFb : ∀ S θ, |F S θ| ≤ C)
    (hFi : ∫⁻ S, ∫⁻ θ, ENNReal.ofReal (Real.exp (F S θ)) ∂P ∂μ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    μ {S | ¬ ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
      (∫ θ, F S θ ∂Q) ≤ (klDiv Q P).toReal + Real.log (1 / δ)} ≤ ENNReal.ofReal δ := by
  let G : Ω → ℝ≥0∞ := fun S => ∫⁻ θ, ENNReal.ofReal (Real.exp (F S θ)) ∂P
  have hG : Measurable G := (ENNReal.measurable_ofReal.comp hF.exp).lintegral_prod_right'
  let ε := ENNReal.ofReal (1 / δ)
  have hε0 : ε ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hεtop : ε ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsub : {S | ¬ ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
      (∫ θ, F S θ ∂Q) ≤ (klDiv Q P).toReal + Real.log (1 / δ)} ⊆ {S | ε ≤ G S} := by
    intro S hS
    simp only [mem_ofPred_eq, not_forall, not_le] at hS
    obtain ⟨Q, hQ, hKL, hlt⟩ := hS
    have hfm : Measurable (F S) := hF.comp (measurable_const.prodMk measurable_id)
    have hDV := integral_sub_log_integral_exp_le_toReal_klDiv hKL hfm (hFb S)
    have hint := (integrable_of_bounded (μ := P) hfm (hFb S)).2
    have hpos := integral_exp_pos (μ := P) hint
    have hlog : Real.log (1 / δ) < Real.log (∫ θ, Real.exp (F S θ) ∂P) := by linarith
    have he := (Real.lt_log_iff_exp_lt hpos).1 hlog
    rw [Real.exp_log (by positivity)] at he
    change ε ≤ ∫⁻ θ, ENNReal.ofReal (Real.exp (F S θ)) ∂P
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal he.le
  calc μ _ ≤ μ {S | ε ≤ G S} := measure_mono hsub
    _ ≤ (∫⁻ S, G S ∂μ) / ε := meas_ge_le_lintegral_div hG.aemeasurable hε0 hεtop
    _ ≤ 1 / ε := by gcongr
    _ = ENNReal.ofReal δ := by
      change (1 : ℝ≥0∞) / ENNReal.ofReal (1 / δ) = ENNReal.ofReal δ
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1
      field_simp

open MathlibExt.InformationTheory.DonskerVaradhan in
private lemma logLaplace_bound {c : ℝ} (hc : 0 < c) (Θ Z : Type*)
    [MeasurableSpace Θ] [MeasurableSpace Z] (P : Measure Θ) [IsProbabilityMeasure P]
    (D : Measure Z) [IsProbabilityMeasure D] (ℓ : Θ → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (hℓ01 : ∀ θ z, ℓ θ z ∈ Icc 0 1)
    (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m => D)
      {S | ¬ ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
        let populationRisk := ∫ θ, (∫ z, ℓ θ z ∂D) ∂Q
        let empiricalRisk := ∫ θ, ((m : ℝ)⁻¹ * ∑ i, ℓ θ (S i)) ∂Q
        let complexity := (klDiv Q P).toReal + Real.log (1 / δ)
        catoniPotential c populationRisk ≤ empiricalRisk + complexity / (c * m) ∧
        populationRisk ≤ catoniInverse c (empiricalRisk + complexity / (c * m)) ∧
        populationRisk ≤ c / (1 - Real.exp (-c)) * empiricalRisk +
          complexity / (m * (1 - Real.exp (-c)))} ≤ ENNReal.ofReal δ := by
  let R : Θ → ℝ := fun θ => ∫ z, ℓ θ z ∂D
  let r : (Fin m → Z) → Θ → ℝ := fun S θ => (m : ℝ)⁻¹ * ∑ i, ℓ θ (S i)
  let F : (Fin m → Z) → Θ → ℝ := fun S θ => (c * m) * (catoniPotential c (R θ) - r S θ)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hcm : 0 < c * m := mul_pos hc hm'
  have hR : Measurable R := (hℓ.stronglyMeasurable.integral_prod_right' (ν := D)).measurable
  have hr : Measurable (Function.uncurry r) := measurable_const.mul
    (Finset.measurable_sum _ fun i _ =>
      hℓ.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst)))
  have hΦ : Measurable (catoniPotential c) := by unfold catoniPotential; fun_prop
  have hF : Measurable (Function.uncurry F) :=
    measurable_const.mul (((hΦ.comp hR).comp measurable_snd).sub hr)
  have hRb : ∀ θ, R θ ∈ Icc 0 1 := risk_mem_Icc D hℓ hℓ01
  have hrb : ∀ S θ, r S θ ∈ Icc 0 1 := fun S θ => empiricalRisk_mem_Icc hℓ01 hm θ S
  have hFb : ∀ S θ, |F S θ| ≤ c * m := by
    intro S θ
    have h1 := potential_mapsTo hc (hRb θ)
    have h2 := hrb S θ
    change |(c * m) * (catoniPotential c (R θ) - r S θ)| ≤ c * m
    rw [abs_mul, abs_of_pos hcm]
    have h3 : |catoniPotential c (R θ) - r S θ| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    nlinarith
  have hFi : ∫⁻ S, ∫⁻ θ, ENNReal.ofReal (Real.exp (F S θ)) ∂P
      ∂(Measure.pi fun _ : Fin m => D) ≤ 1 := by
    have hFm : Measurable fun p : (Fin m → Z) × Θ =>
        ENNReal.ofReal (Real.exp (F p.1 p.2)) := ENNReal.measurable_ofReal.comp hF.exp
    rw [lintegral_lintegral_swap hFm.aemeasurable]
    calc
      ∫⁻ θ, ∫⁻ S, ENNReal.ofReal (Real.exp (F S θ))
          ∂(Measure.pi fun _ : Fin m => D) ∂P ≤ ∫⁻ _θ, (1 : ℝ≥0∞) ∂P := by
        refine lintegral_mono fun θ => ?_
        have hfm : Measurable fun S => F S θ := hF.comp (measurable_id.prodMk measurable_const)
        rw [← ofReal_integral_eq_lintegral_ofReal
          (integrable_of_bounded hfm (fun S => hFb S θ)).2
          (ae_of_all _ fun _ => (Real.exp_pos _).le), ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal
          (sample_moment D (hℓ.comp (measurable_const.prodMk measurable_id)) (hℓ01 θ) hc hm)
      _ = 1 := by simp
  have htail := posterior_tail (Measure.pi fun _ : Fin m => D) P hF hFb hFi hδ
  refine (measure_mono ?_).trans htail
  intro S hS
  change ¬ ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
    (∫ θ, F S θ ∂Q) ≤ (klDiv Q P).toReal + Real.log (1 / δ)
  intro hgood
  apply hS
  intro Q hQ hKL
  have hrm : Measurable (r S) := hr.comp (measurable_const.prodMk measurable_id)
  have hRi : Integrable R Q := (integrable_of_bounded hR (C := 1) fun θ => by
    rw [abs_of_nonneg (hRb θ).1]; exact (hRb θ).2).1
  have hri : Integrable (r S) Q := (integrable_of_bounded hrm (C := 1) fun θ => by
    rw [abs_of_nonneg (hrb S θ).1]; exact (hrb S θ).2).1
  have hΦi : Integrable (fun θ => catoniPotential c (R θ)) Q :=
    (integrable_of_bounded (hΦ.comp hR) (C := 1) fun θ => by
      have h := potential_mapsTo hc (hRb θ)
      change |catoniPotential c (R θ)| ≤ 1
      rw [abs_of_nonneg h.1]; exact h.2).1
  have hRp : (∫ θ, R θ ∂Q) ∈ Icc 0 1 := ⟨integral_nonneg fun θ => (hRb θ).1,
    (integral_mono hRi (integrable_const 1) fun θ => (hRb θ).2).trans (by simp)⟩
  have hJ := (potential_convex hc).map_integral_le (potential_continuous hc) isClosed_Icc
    (ae_of_all _ hRb) hRi hΦi
  have hD := hgood Q hQ hKL
  change (∫ θ, (c * m) * (catoniPotential c (R θ) - r S θ) ∂Q) ≤
    (klDiv Q P).toReal + Real.log (1 / δ) at hD
  rw [integral_const_mul, integral_sub hΦi hri] at hD
  have hpot : catoniPotential c (∫ θ, R θ ∂Q) ≤ ∫ θ, r S θ ∂Q +
      ((klDiv Q P).toReal + Real.log (1 / δ)) / (c * m) := by
    have h : catoniPotential c (∫ θ, R θ ∂Q) - (∫ θ, r S θ ∂Q) ≤
        ((klDiv Q P).toReal + Real.log (1 / δ)) / (c * m) := by
      apply (le_div_iff₀ hcm).2
      nlinarith [mul_le_mul_of_nonneg_left hJ hcm.le]
    linarith
  have hinv := (potential_order hc hRp _).1 hpot
  refine ⟨hpot, hinv, hinv.trans ?_⟩
  have hexp := Real.add_one_le_exp
    (-c * ((∫ θ, r S θ ∂Q) + ((klDiv Q P).toReal + Real.log (1 / δ)) / (c * m)))
  unfold catoniInverse
  apply (div_le_iff₀ (denominator_pos hc)).2
  have he : (c / (1 - Real.exp (-c)) * (∫ θ, r S θ ∂Q) +
      ((klDiv Q P).toReal + Real.log (1 / δ)) / (m * (1 - Real.exp (-c)))) *
      (1 - Real.exp (-c)) =
      c * ((∫ θ, r S θ ∂Q) + ((klDiv Q P).toReal + Real.log (1 / δ)) / (c * m)) := by
    field_simp [hc.ne', hm'.ne', (denominator_pos hc).ne']
  rw [he]
  linarith

open MathlibExt.InformationTheory.DonskerVaradhan in
private lemma posterior_indicator {Θ : Type*} [MeasurableSpace Θ]
    (Q P : Measure Θ) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (hKL : klDiv Q P ≠ ⊤) {f : Θ → ℝ} (hf : Measurable f) {B : ℝ}
    (hfb : ∀ θ, |f θ| ≤ B) {A : Set Θ} (hA : MeasurableSet A)
    (hQA : ∀ᵐ θ ∂Q, θ ∈ A) :
    Real.exp ((∫ θ, f θ ∂Q) - (klDiv Q P).toReal) ≤
      ∫ θ, A.indicator (fun θ => Real.exp (f θ)) θ ∂P := by
  classical
  apply le_of_forall_pos_le_add
  intro ε hε
  let f' : Θ → ℝ := fun θ => if θ ∈ A then f θ else f θ + (Real.log ε - B)
  have hfm : Measurable f' := Measurable.ite hA hf (hf.add measurable_const)
  have hfb' : ∀ θ, |f' θ| ≤ B + |Real.log ε - B| := by
    intro θ
    dsimp [f']
    split_ifs
    · exact (hfb θ).trans (le_add_of_nonneg_right (abs_nonneg _))
    · exact (abs_add_le _ _).trans (add_le_add (hfb θ) le_rfl)
  have heq : (∫ θ, f' θ ∂Q) = ∫ θ, f θ ∂Q := by
    apply integral_congr_ae
    filter_upwards [hQA] with θ hθ
    simp [f', hθ]
  have hDV := integral_sub_log_integral_exp_le_toReal_klDiv hKL hfm hfb'
  have hint' := (integrable_of_bounded (μ := P) hfm hfb').2
  have hpos := integral_exp_pos (μ := P) hint'
  have hexp : Real.exp ((∫ θ, f θ ∂Q) - (klDiv Q P).toReal) ≤
      ∫ θ, Real.exp (f' θ) ∂P := by
    apply (Real.le_log_iff_exp_le hpos).1
    rw [heq] at hDV
    linarith
  have hint := (integrable_of_bounded (μ := P) hf hfb).2.indicator hA
  have hle : ∀ θ, Real.exp (f' θ) ≤ A.indicator (fun θ => Real.exp (f θ)) θ + ε := by
    intro θ
    by_cases hθ : θ ∈ A
    · simp [f', hθ, hε.le]
    · simp only [f', ite_eq_right hθ, indicator_of_notMem hθ, zero_add]
      calc Real.exp (f θ + (Real.log ε - B)) ≤ Real.exp (Real.log ε) :=
          Real.exp_le_exp.mpr (by linarith [le_abs_self (f θ), hfb θ])
        _ = ε := Real.exp_log hε
  have hi := integral_mono hint' (hint.add (integrable_const ε)) hle
  change (∫ θ, Real.exp (f' θ) ∂P) ≤
    ∫ θ, A.indicator (fun θ => Real.exp (f θ)) θ + ε ∂P at hi
  rw [integral_add hint (integrable_const ε)] at hi
  simpa using hexp.trans hi

open MathlibExt.InformationTheory.DonskerVaradhan in
private lemma zero_loss_moment {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] {g : Z → ℝ} (hg : Measurable g)
    (hg01 : ∀ z, g z ∈ Icc 0 1) :
    (∫ z, (if g z = 0 then Real.exp (∫ z', g z' ∂D) else 0) ∂D) ≤ 1 := by
  classical
  let E := ∫ z, g z ∂D
  have hE : E ∈ Icc 0 1 :=
    risk_mem_Icc (ℓ := fun _ : Unit => g) D (hg.comp measurable_snd) (fun _ => hg01) ()
  have hgi : Integrable g D := (integrable_of_bounded hg (C := 1) fun z => by
    rw [abs_of_nonneg (hg01 z).1]; exact (hg01 z).2).1
  have hA : MeasurableSet {z | g z = 0} := measurableSet_eq_fun hg measurable_const
  have hI : Integrable (fun z => if g z = 0 then (1 : ℝ) else 0) D := by
    have hmeas : Measurable fun z => if g z = 0 then (1 : ℝ) else 0 :=
      Measurable.ite hA measurable_const measurable_const
    exact (integrable_of_bounded hmeas (C := 1) fun z => by split_ifs <;> norm_num).1
  have hle : ∫ z, (if g z = 0 then (1 : ℝ) else 0) ∂D ≤ 1 - E := by
    have hpoint : ∀ z, (if g z = 0 then (1 : ℝ) else 0) ≤ 1 - g z := by
      intro z
      split_ifs with hz
      · simp [hz]
      · linarith [(hg01 z).2]
    have hi := integral_mono hI ((integrable_const (1 : ℝ)).sub hgi) hpoint
    change _ ≤ ∫ z, 1 - g z ∂D at hi
    rw [integral_sub (integrable_const _) hgi] at hi
    simpa [E] using hi
  have he : Real.exp E * (1 - E) ≤ 1 := by
    have h1 := Real.add_one_le_exp (-E)
    have h2 : Real.exp E * Real.exp (-E) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos E]
  calc (∫ z, (if g z = 0 then Real.exp E else 0) ∂D)
      = Real.exp E * ∫ z, (if g z = 0 then (1 : ℝ) else 0) ∂D := by
        rw [← integral_const_mul]
        congr 1
        ext z
        split_ifs <;> simp
    _ ≤ Real.exp E * (1 - E) := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ ≤ 1 := he

private lemma zero_sample_moment {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] {g : Z → ℝ} (hg : Measurable g)
    (hg01 : ∀ z, g z ∈ Icc 0 1) {m : ℕ} (hm : 0 < m) :
    ∫ S, (if (m : ℝ)⁻¹ * ∑ i, g (S i) = 0 then
      Real.exp ((m : ℝ) * ∫ z, g z ∂D) else 0) ∂(Measure.pi fun _ : Fin m => D) ≤ 1 := by
  classical
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have he : ∀ S : Fin m → Z,
      (if (m : ℝ)⁻¹ * ∑ i, g (S i) = 0 then Real.exp ((m : ℝ) * ∫ z, g z ∂D) else 0) =
      ∏ i, (if g (S i) = 0 then Real.exp (∫ z, g z ∂D) else 0) := by
    intro S
    have hz : (m : ℝ)⁻¹ * ∑ i, g (S i) = 0 ↔ ∀ i, g (S i) = 0 := by
      rw [mul_eq_zero, inv_eq_zero, or_iff_right hm']
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => (hg01 (S i)).1).trans
        (by simp)
    by_cases h : ∀ i, g (S i) = 0
    · simp [h, ← Real.exp_nat_mul]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [ite_eq_right (mt hz.mp (not_forall.mpr ⟨i, hi⟩))]
      symm
      apply Finset.prod_eq_zero_iff.mpr
      exact ⟨i, Finset.mem_univ i, ite_eq_right hi⟩
  calc ∫ S, (if (m : ℝ)⁻¹ * ∑ i, g (S i) = 0 then
          Real.exp ((m : ℝ) * ∫ z, g z ∂D) else 0) ∂(Measure.pi fun _ : Fin m => D)
      = ∏ _i : Fin m, ∫ z, (if g z = 0 then Real.exp (∫ z', g z' ∂D) else 0) ∂D := by
        simp_rw [he]
        exact integral_fintype_prod_eq_prod
          (fun _ z => if g z = 0 then Real.exp (∫ z', g z' ∂D) else 0)
    _ ≤ ∏ _i : Fin m, (1 : ℝ) := Finset.prod_le_prod₀
      (fun _ _ => integral_nonneg fun _ => by split_ifs <;> positivity)
      (fun _ _ => zero_loss_moment D hg hg01)
    _ = 1 := by simp

open MathlibExt.InformationTheory.DonskerVaradhan in
private lemma realizable_bound (Θ Z : Type*) [MeasurableSpace Θ] [MeasurableSpace Z]
    (P : Measure Θ) [IsProbabilityMeasure P] (D : Measure Z) [IsProbabilityMeasure D]
    (ℓ : Θ → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ θ z, ℓ θ z ∈ Icc 0 1) (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m => D)
      {S | ¬ ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
        (∫ θ, ((m : ℝ)⁻¹ * ∑ i, ℓ θ (S i)) ∂Q) = 0 →
        (∫ θ, (∫ z, ℓ θ z ∂D) ∂Q) ≤
          ((klDiv Q P).toReal + Real.log (1 / δ)) / m} ≤ ENNReal.ofReal δ := by
  classical
  let R : Θ → ℝ := fun θ => ∫ z, ℓ θ z ∂D
  let r : (Fin m → Z) → Θ → ℝ := fun S θ => (m : ℝ)⁻¹ * ∑ i, ℓ θ (S i)
  let H : (Fin m → Z) → Θ → ℝ := fun S θ =>
    if r S θ = 0 then Real.exp ((m : ℝ) * R θ) else 0
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hR : Measurable R := (hℓ.stronglyMeasurable.integral_prod_right' (ν := D)).measurable
  have hr : Measurable (Function.uncurry r) := measurable_const.mul
    (Finset.measurable_sum _ fun i _ =>
      hℓ.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst)))
  have hA : MeasurableSet {p : (Fin m → Z) × Θ | r p.1 p.2 = 0} :=
    measurableSet_eq_fun hr measurable_const
  have hH : Measurable (Function.uncurry H) := Measurable.ite hA
    (measurable_const.mul (hR.comp measurable_snd)).exp measurable_const
  have hRb : ∀ θ, R θ ∈ Icc 0 1 := risk_mem_Icc D hℓ hℓ01
  have hrb : ∀ S θ, r S θ ∈ Icc 0 1 := fun S θ => empiricalRisk_mem_Icc hℓ01 hm θ S
  have hHb : ∀ S θ, |H S θ| ≤ Real.exp m := by
    intro S θ
    dsimp [H]
    split_ifs
    · rw [abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      nlinarith [(hRb θ).2]
    · simpa only [abs_zero] using (Real.exp_pos (m : ℝ)).le
  have hH0 : ∀ S θ, 0 ≤ H S θ := by intro S θ; dsimp [H]; split_ifs <;> positivity
  let G : (Fin m → Z) → ℝ≥0∞ := fun S => ∫⁻ θ, ENNReal.ofReal (H S θ) ∂P
  have hG : Measurable G := (ENNReal.measurable_ofReal.comp hH).lintegral_prod_right'
  have hGi : ∫⁻ S, G S ∂(Measure.pi fun _ : Fin m => D) ≤ 1 := by
    have hHm : Measurable fun p : (Fin m → Z) × Θ => ENNReal.ofReal (H p.1 p.2) :=
      ENNReal.measurable_ofReal.comp hH
    rw [show G = fun S => ∫⁻ θ, ENNReal.ofReal (H S θ) ∂P from rfl,
      lintegral_lintegral_swap hHm.aemeasurable]
    calc
      ∫⁻ θ, ∫⁻ S, ENNReal.ofReal (H S θ) ∂(Measure.pi fun _ : Fin m => D) ∂P
          ≤ ∫⁻ _θ, (1 : ℝ≥0∞) ∂P := by
        refine lintegral_mono fun θ => ?_
        have hhm : Measurable fun S => H S θ := hH.comp (measurable_id.prodMk measurable_const)
        rw [← ofReal_integral_eq_lintegral_ofReal
          (integrable_of_bounded hhm (fun S => hHb S θ)).1 (ae_of_all _ fun S => hH0 S θ),
          ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (zero_sample_moment D
          (hℓ.comp (measurable_const.prodMk measurable_id)) (hℓ01 θ) hm)
      _ = 1 := by simp
  let ε := ENNReal.ofReal (1 / δ)
  have hε0 : ε ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hεtop : ε ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsub : {S : Fin m → Z | ¬ ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
      (∫ θ, r S θ ∂Q) = 0 → (∫ θ, R θ ∂Q) ≤
        ((klDiv Q P).toReal + Real.log (1 / δ)) / m} ⊆ {S | ε ≤ G S} := by
    intro S hS
    simp only [mem_ofPred_eq, not_forall, not_le] at hS
    obtain ⟨Q, hQ, hKL, hzero, hlt⟩ := hS
    have hrm : Measurable (r S) := hr.comp (measurable_const.prodMk measurable_id)
    have hri : Integrable (r S) Q := (integrable_of_bounded hrm (C := 1) fun θ => by
      rw [abs_of_nonneg (hrb S θ).1]; exact (hrb S θ).2).1
    have hQA : ∀ᵐ θ ∂Q, r S θ = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun θ => (hrb S θ).1) hri).1 hzero
    have hAm : MeasurableSet {θ | r S θ = 0} := measurableSet_eq_fun hrm measurable_const
    have hfm : Measurable fun θ => (m : ℝ) * R θ := measurable_const.mul hR
    have hfb : ∀ θ, |(m : ℝ) * R θ| ≤ m := by
      intro θ
      rw [abs_mul, abs_of_pos hm', abs_of_nonneg (hRb θ).1]
      nlinarith [(hRb θ).2]
    have hpost := posterior_indicator Q P hKL hfm hfb hAm hQA
    rw [integral_const_mul] at hpost
    have heq : (∫ θ, {θ | r S θ = 0}.indicator (fun θ => Real.exp ((m : ℝ) * R θ)) θ ∂P) =
        ∫ θ, H S θ ∂P := by
      apply integral_congr_ae
      apply ae_of_all
      intro θ
      by_cases hθ : r S θ = 0 <;> simp [H, hθ]
    rw [heq] at hpost
    have hlog : Real.log (1 / δ) < (m : ℝ) * (∫ θ, R θ ∂Q) - (klDiv Q P).toReal := by
      have h := (div_lt_iff₀ hm').1 hlt
      nlinarith
    have he : 1 / δ < ∫ θ, H S θ ∂P := by
      have h := Real.exp_lt_exp.mpr hlog
      rw [Real.exp_log (by positivity)] at h
      exact h.trans_le hpost
    have hhm : Measurable (H S) := hH.comp (measurable_const.prodMk measurable_id)
    change ε ≤ ∫⁻ θ, ENNReal.ofReal (H S θ) ∂P
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_bounded hhm (hHb S)).1
      (ae_of_all _ (hH0 S))]
    exact ENNReal.ofReal_le_ofReal he.le
  calc (Measure.pi fun _ : Fin m => D) _ ≤ (Measure.pi fun _ : Fin m => D) {S | ε ≤ G S} :=
      measure_mono hsub
    _ ≤ (∫⁻ S, G S ∂(Measure.pi fun _ : Fin m => D)) / ε :=
      meas_ge_le_lintegral_div hG.aemeasurable hε0 hεtop
    _ ≤ 1 / ε := by gcongr
    _ = ENNReal.ofReal δ := by
      change (1 : ℝ≥0∞) / ENNReal.ofReal (1 / δ) = ENNReal.ofReal δ
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1
      field_simp

/-- **Catoni's log-Laplace PAC-Bayes bound.** For `c > 0`, the potential is convex and
strictly increasing on `[0, 1]`, lies below the identity, and maps `[0, 1]` onto itself with
inverse `catoniInverse c`. Its order equivalence uses the inverse expression at any real
threshold, including thresholds outside `[0, 1]`.

For any jointly measurable loss in `[0, 1]`, prior probability measure `P`, data probability
measure `D`, sample size `m > 0`, and `δ > 0`, with probability at least `1 - δ` over the
product sample law, every probability posterior `Q` of finite `KL(Q ‖ P)` satisfies the
potential bound, its inverse form, and its linearized refinement displayed below. A separate
probability guarantee of at least `1 - δ` gives the bound with denominator `m` for all
posteriors of zero empirical risk. These two guarantees need not use the same event; the
realizable refinement does not take a limit in the event depending on `c`. Failure events
are bounded by outer measure, so their measurability is not an additional hypothesis.

Source: O. Catoni, *PAC-Bayesian Supervised Classification: The Thermodynamics of Statistical
Learning*, Institute of Mathematical Statistics, 2007. -/
public theorem catoni_pacBayes_logLaplace {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ (Icc 0 1) (catoniPotential c) ∧
    StrictMonoOn (catoniPotential c) (Icc 0 1) ∧
    (∀ p ∈ Icc 0 1, catoniPotential c p ≤ p) ∧
    MapsTo (catoniPotential c) (Icc 0 1) (Icc 0 1) ∧
    MapsTo (catoniInverse c) (Icc 0 1) (Icc 0 1) ∧
    (∀ p ∈ Icc 0 1, catoniInverse c (catoniPotential c p) = p) ∧
    (∀ y ∈ Icc 0 1, catoniPotential c (catoniInverse c y) = y) ∧
    (∀ p ∈ Icc 0 1, ∀ y : ℝ,
      catoniPotential c p ≤ y ↔ p ≤ catoniInverse c y) ∧
    (∀ (Θ Z : Type*) [MeasurableSpace Θ] [MeasurableSpace Z]
      (P : Measure Θ) [IsProbabilityMeasure P] (D : Measure Z) [IsProbabilityMeasure D]
      (ℓ : Θ → Z → ℝ) (_hℓ : Measurable (Function.uncurry ℓ))
      (_hℓ01 : ∀ θ z, ℓ θ z ∈ Icc 0 1) (m : ℕ) (_hm : 0 < m)
      (δ : ℝ) (_hδ : 0 < δ),
      (Measure.pi fun _ : Fin m => D)
        {S | ¬ ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
          let populationRisk := ∫ θ, (∫ z, ℓ θ z ∂D) ∂Q
          let empiricalRisk := ∫ θ, ((m : ℝ)⁻¹ * ∑ i, ℓ θ (S i)) ∂Q
          let complexity := (klDiv Q P).toReal + Real.log (1 / δ)
          catoniPotential c populationRisk ≤ empiricalRisk + complexity / (c * m) ∧
          populationRisk ≤ catoniInverse c (empiricalRisk + complexity / (c * m)) ∧
          populationRisk ≤ c / (1 - Real.exp (-c)) * empiricalRisk +
            complexity / (m * (1 - Real.exp (-c)))} ≤ ENNReal.ofReal δ ∧
      (Measure.pi fun _ : Fin m => D)
        {S | ¬ ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
          (∫ θ, ((m : ℝ)⁻¹ * ∑ i, ℓ θ (S i)) ∂Q) = 0 →
          (∫ θ, (∫ z, ℓ θ z ∂D) ∂Q) ≤
            ((klDiv Q P).toReal + Real.log (1 / δ)) / m} ≤ ENNReal.ofReal δ)
    := by
  refine ⟨potential_convex hc, potential_strictMono hc, fun _ hp => potential_le hc hp,
    potential_mapsTo hc, inverse_mapsTo hc, fun _ hp => inverse_potential hc hp,
    fun y _ => potential_inverse hc y, fun _ hp y => potential_order hc hp y, ?_⟩
  intro Θ Z _ _ P _ D _ ℓ hℓ hℓ01 m hm δ hδ
  exact ⟨logLaplace_bound hc Θ Z P D ℓ hℓ hℓ01 m hm δ hδ,
    realizable_bound Θ Z P D ℓ hℓ hℓ01 m hm δ hδ⟩

end MathlibExt.Probability.PACBayes
