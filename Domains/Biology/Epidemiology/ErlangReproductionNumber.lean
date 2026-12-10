/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.EulerLotka
public import Domains.Biology.Epidemiology.NextGenerationMatrix
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Domains.Biology.Epidemiology.SEIR


/-!
# Reproduction number with Erlang latent and infectious periods

`WantedExt.Biology.ErlangReproductionNumberWanted.infectiousProbability` gives the infectious-age
probability for independent Erlang periods.
`WantedExt.Biology.ErlangReproductionNumberWanted.erlangGrowthConversion` converts positive growth
rates to reproduction numbers.

## Main results

`WantedExt.Biology.ErlangReproductionNumberWanted.reproductionNumber_erlang` relates the renewal
integral and generation law to the conversion, its limits, monotonicity, and doubling time.

Sources: S. Sanche et al., "High contagiousness and rapid spread of severe acute respiratory
syndrome coronavirus 2", Emerging Infectious Diseases 26(7) (2020), 1470–1477, Results
("Estimating R0") and Appendix 2, https://doi.org/10.3201/eid2607.200282;
H. J. Wearing, P. Rohani and M. J. Keeling, "Appropriate models for the management of infectious
diseases", PLoS Medicine 2(7) (2005), e174, https://doi.org/10.1371/journal.pmed.0020174.
-/

@[expose] public section

namespace WantedExt.Biology.ErlangReproductionNumberWanted

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
open MathlibExt.Biology.Epidemiology

/-- Probability of infectiousness at infection age `a`, for independent latent and infectious
periods with Erlang shapes `m`, `n` and rates `m * σ`, `n * γ`, respectively. -/
noncomputable def infectiousProbability (m n : ℕ) (σ γ a : ℝ) : ℝ :=
  ((gammaMeasure (m : ℝ) (m * σ)).prod (gammaMeasure (n : ℝ) (n * γ))).real
    {p : ℝ × ℝ | p.1 ≤ a ∧ a < p.1 + p.2}

/-- The Erlang growth-rate conversion
`r / γ * (1 + r / (m * σ)) ^ m / (1 - (1 + r / (n * γ)) ^ (-n))`, for latent and infectious
shapes `m`, `n` with means `1 / σ`, `1 / γ`. For `m, n ≥ 1`, `σ, γ, r > 0`, independent latent
and infectious periods and constant infectivity while infectious, it is the reproduction number
implied by the growth rate `r` (`reproductionNumber_erlang`). -/
noncomputable def erlangGrowthConversion (m n : ℕ) (σ γ r : ℝ) : ℝ :=
  r / γ * (1 + r / (m * σ)) ^ m / (1 - ((1 + r / (n * γ)) ^ n)⁻¹)

private lemma probability_measurable (m n : ℕ) (σ γ : ℝ)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hσ : 0 < σ) (hγ : 0 < γ) :
    Measurable (infectiousProbability m n σ γ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  let := isProbabilityMeasure_gammaMeasure hm0 (mul_pos hm0 hσ)
  let := isProbabilityMeasure_gammaMeasure hn0 (mul_pos hn0 hγ)
  have hs : MeasurableSet {z : ℝ × (ℝ × ℝ) | z.2.1 ≤ z.1 ∧ z.1 < z.2.1 + z.2.2} :=
    (measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst).inter
      (measurableSet_lt measurable_fst
        ((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd)))
  exact (measurable_measure_prodMk_left hs).ennreal_toReal

private lemma probability_bounds (m n : ℕ) (σ γ a : ℝ)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hσ : 0 < σ) (hγ : 0 < γ) :
    0 ≤ infectiousProbability m n σ γ a ∧ infectiousProbability m n σ γ a ≤ 1 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  let := isProbabilityMeasure_gammaMeasure hm0 (mul_pos hm0 hσ)
  let := isProbabilityMeasure_gammaMeasure hn0 (mul_pos hn0 hγ)
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

private lemma probability_zero_of_neg (m n : ℕ) (σ γ a : ℝ)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hσ : 0 < σ) (hγ : 0 < γ) (ha : a < 0) :
    infectiousProbability m n σ γ a = 0 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  let := isProbabilityMeasure_gammaMeasure hm0 (mul_pos hm0 hσ)
  let := isProbabilityMeasure_gammaMeasure hn0 (mul_pos hn0 hγ)
  let μ := (gammaMeasure (m : ℝ) (m * σ)).prod (gammaMeasure (n : ℝ) (n * γ))
  have hp : ∀ᵐ p ∂μ, 0 ≤ p.1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const measurable_fst)).2
    filter_upwards [ae_nonneg_gammaMeasure (m : ℝ) (m * σ)] with x hx
    exact ae_of_all _ fun _ => hx
  have he : μ {p : ℝ × ℝ | p.1 ≤ a ∧ a < p.1 + p.2} = 0 := by
    have hh : ∀ᵐ p ∂μ, ¬(p.1 ≤ a ∧ a < p.1 + p.2) := by
      filter_upwards [hp] with p hp
      intro h
      exact (not_le_of_gt ha) (hp.trans h.1)
    simpa only [not_not] using ae_iff.mp hh
  change (μ {p : ℝ × ℝ | p.1 ≤ a ∧ a < p.1 + p.2}).toReal = 0
  rw [he, ENNReal.toReal_zero]

private lemma weighted_integrable (m n : ℕ) (σ γ r : ℝ)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hσ : 0 < σ) (hγ : 0 < γ) (hr : 0 < r) :
    IntegrableOn (fun a => Real.exp (-r * a) * infectiousProbability m n σ γ a) (Ici 0) := by
  have he : IntegrableOn (fun a : ℝ => Real.exp (-r * a)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0
  apply he.mono' ((by fun_prop : Measurable (fun a : ℝ => Real.exp (-r * a))).mul
    (probability_measurable m n σ γ hm hn hσ hγ)).aestronglyMeasurable
  filter_upwards with a
  obtain ⟨hp0, hp1⟩ := probability_bounds m n σ γ a hm hn hσ hγ
  change ‖Real.exp (-r * a) * infectiousProbability m n σ γ a‖ ≤ Real.exp (-r * a)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hp0)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le hp1

private noncomputable def occupationIndicator (z : (ℝ × ℝ) × ℝ) : ℝ :=
  if z.1.1 ≤ z.2 ∧ z.2 < z.1.1 + z.1.2 then 1 else 0

private lemma occupation_integral (m n : ℕ) (σ γ : ℝ)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hσ : 0 < σ) (hγ : 0 < γ) :
    Integrable occupationIndicator
        (((gammaMeasure (m : ℝ) (m * σ)).prod
          (gammaMeasure (n : ℝ) (n * γ))).prod volume) ∧
      Integrable (infectiousProbability m n σ γ) ∧
      (∫ a : ℝ, infectiousProbability m n σ γ a) = 1 / γ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  let := isProbabilityMeasure_gammaMeasure hm0 (mul_pos hm0 hσ)
  let := isProbabilityMeasure_gammaMeasure hn0 (mul_pos hn0 hγ)
  let μ := gammaMeasure (m : ℝ) (m * σ)
  let ν := gammaMeasure (n : ℝ) (n * γ)
  let ρ := μ.prod ν
  let F := occupationIndicator
  have hF : Measurable F := by
    have hs : MeasurableSet {z : (ℝ × ℝ) × ℝ |
        z.1.1 ≤ z.2 ∧ z.2 < z.1.1 + z.1.2} :=
      (measurableSet_le (measurable_fst.comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd
          ((measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst)))
    exact measurable_const.ite hs measurable_const
  have hf (p : ℝ × ℝ) : (fun a : ℝ => F (p, a)) =
      (Ico p.1 (p.1 + p.2)).indicator 1 := by
    funext a
    simp only [F, occupationIndicator, indicator, mem_Ico, Pi.one_apply]
  have hi (p : ℝ × ℝ) : Integrable (fun a : ℝ => F (p, a)) := by
    rw [hf]
    exact (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (by
        rw [Real.volume_Ico]
        exact ENNReal.ofReal_ne_top))
  have he (p : ℝ × ℝ) (hp : 0 ≤ p.2) : (∫ a : ℝ, F (p, a)) = p.2 := by
    rw [hf]
    rw [integral_indicator_one measurableSet_Ico, Real.volume_real_Ico_of_le (by linarith)]
    ring
  have hnorm (p : ℝ × ℝ) : (fun a : ℝ => ‖F (p, a)‖) = fun a => F (p, a) := by
    funext a
    dsimp [F, occupationIndicator]
    split_ifs <;> norm_num
  have hp : ∀ᵐ p ∂ρ, 0 ≤ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const measurable_snd)).2
    exact ae_of_all _ fun _ => ae_nonneg_gammaMeasure (n : ℝ) (n * γ)
  have houter : Integrable (fun p => ∫ a : ℝ, ‖F (p, a)‖) ρ := by
    apply ((integrable_id_gammaMeasure hn0 (mul_pos hn0 hγ)).comp_snd μ).congr
    filter_upwards [hp] with p hp
    rw [hnorm, he p hp]
    rfl
  have hint : Integrable F (ρ.prod volume) :=
    (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨ae_of_all _ hi, houter⟩
  have hprob (a : ℝ) : infectiousProbability m n σ γ a = ∫ p, F (p, a) ∂ρ := by
    have hs : MeasurableSet {p : ℝ × ℝ | p.1 ≤ a ∧ a < p.1 + p.2} :=
      (measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))
    change ρ.real {p : ℝ × ℝ | p.1 ≤ a ∧ a < p.1 + p.2} = ∫ p, F (p, a) ∂ρ
    simpa only [F, occupationIndicator, indicator, mem_ofPred_eq, Pi.one_apply]
      using (integral_indicator_one (μ := ρ) hs).symm
  refine ⟨hint, hint.integral_prod_right.congr (ae_of_all _ fun a => (hprob a).symm), ?_⟩
  calc
    (∫ a : ℝ, infectiousProbability m n σ γ a) = ∫ a, ∫ p, F (p, a) ∂ρ :=
      integral_congr_ae (ae_of_all _ hprob)
    _ = ∫ p, (∫ a : ℝ, F (p, a)) ∂ρ := (integral_integral_swap (f := fun p a => F (p, a)) hint).symm
    _ = ∫ p, p.2 ∂ρ := integral_congr_ae (hp.mono fun p hp => he p hp)
    _ = 1 / γ := by
      change (∫ p : ℝ × ℝ, p.2 ∂μ.prod ν) = 1 / γ
      rw [integral_fun_snd (μ := μ) (ν := ν) (fun x : ℝ => x)]
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      have h := integral_pow_mul_exp_neg_mul_gammaMeasure hn0 (mul_pos hn0 hγ)
        (c := 0) (by positivity) 1
      simp only [pow_one, zero_mul, neg_zero, Real.exp_zero, mul_one,
        add_zero, ascPochhammer_one, Polynomial.eval_X, Nat.cast_one] at h
      rw [h, Real.rpow_add_one (mul_pos hn0 hγ).ne']
      field_simp

private lemma erlang_laplace (k : ℕ) (rate r : ℝ)
    (hk : 1 ≤ k) (hRate : 0 < rate) (hr : 0 < r) :
    (∫ x, Real.exp (-r * x) ∂gammaMeasure (k : ℝ) (k * rate)) =
      ((1 + r / (k * rate)) ^ k)⁻¹ := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have h := EulerLotka.reproductionNumber_gammaMeasure hk0 (mul_pos hk0 hRate)
    (r := r) (by linarith [mul_pos hk0 hRate])
  rw [EulerLotka.reproductionNumber, Real.rpow_natCast] at h
  change mgf id (gammaMeasure (k : ℝ) (k * rate)) (-r) = _
  simpa only [inv_inv] using congrArg (fun x : ℝ => x⁻¹) h

private lemma weighted_occupation_integral (m n : ℕ) (σ γ r : ℝ)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hσ : 0 < σ) (hγ : 0 < γ) (hr : 0 < r) :
    (∫ a in Ici (0 : ℝ), Real.exp (-r * a) * infectiousProbability m n σ γ a) =
      ((1 + r / (m * σ)) ^ m)⁻¹ *
        (1 - ((1 + r / (n * γ)) ^ n)⁻¹) / r := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  let := isProbabilityMeasure_gammaMeasure hm0 (mul_pos hm0 hσ)
  let := isProbabilityMeasure_gammaMeasure hn0 (mul_pos hn0 hγ)
  let μ := gammaMeasure (m : ℝ) (m * σ)
  let ν := gammaMeasure (n : ℝ) (n * γ)
  let ρ := μ.prod ν
  let G : (ℝ × ℝ) × ℝ → ℝ := fun z => Real.exp (-r * z.2) * occupationIndicator z
  obtain ⟨hjoint, _, _⟩ := occupation_integral m n σ γ hm hn hσ hγ
  have hp : ∀ᵐ p ∂ρ, 0 ≤ p.1 ∧ 0 ≤ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae
      ((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_const measurable_snd))).2
    filter_upwards [ae_nonneg_gammaMeasure (m : ℝ) (m * σ)] with x hx
    filter_upwards [ae_nonneg_gammaMeasure (n : ℝ) (n * γ)] with y hy
    exact ⟨hx, hy⟩
  have hG : Integrable G (ρ.prod volume) := by
    apply hjoint.mono'
    · have hF : Measurable occupationIndicator := by
        apply measurable_const.ite _ measurable_const
        exact (measurableSet_le (measurable_fst.comp measurable_fst) measurable_snd).inter
          (measurableSet_lt measurable_snd
            ((measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst)))
      exact ((by fun_prop : Measurable (fun z : (ℝ × ℝ) × ℝ => Real.exp (-r * z.2))).mul
        hF).aestronglyMeasurable
    · have hx : ∀ᵐ (z : (ℝ × ℝ) × ℝ) ∂ρ.prod volume, 0 ≤ z.1.1 ∧ 0 ≤ z.1.2 := by
        apply (Measure.ae_prod_iff_ae_ae
          ((measurableSet_le measurable_const (measurable_fst.comp measurable_fst)).inter
            (measurableSet_le measurable_const (measurable_snd.comp measurable_fst)))).2
        exact hp.mono fun _ hp => ae_of_all _ fun _ => hp
      filter_upwards [hx] with z hz
      rcases z with ⟨p, a⟩
      dsimp [G, occupationIndicator]
      split_ifs with h
      · simp only [mul_one, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le)
          (hz.1.trans h.1))
      · norm_num
  have hinner (p : ℝ × ℝ) (hp : 0 ≤ p.2) :
      (∫ a : ℝ, G (p, a)) = Real.exp (-r * p.1) * (1 - Real.exp (-r * p.2)) / r := by
    have he : (fun a : ℝ => G (p, a)) =
        (Ico p.1 (p.1 + p.2)).indicator (fun a => Real.exp (-r * a)) := by
      funext a
      simp only [G, occupationIndicator, indicator, mem_Ico]
      split_ifs <;> simp
    rw [he, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hr.ne'), integral_exp,
      smul_eq_mul, mul_add, Real.exp_add]
    field_simp
    ring
  have hprob (a : ℝ) : Real.exp (-r * a) * infectiousProbability m n σ γ a =
      ∫ p, G (p, a) ∂ρ := by
    change Real.exp (-r * a) * infectiousProbability m n σ γ a =
      ∫ p, Real.exp (-r * a) * occupationIndicator (p, a) ∂ρ
    rw [integral_const_mul]
    congr 1
    have hs : MeasurableSet {p : ℝ × ℝ | p.1 ≤ a ∧ a < p.1 + p.2} :=
      (measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))
    change ρ.real {p : ℝ × ℝ | p.1 ≤ a ∧ a < p.1 + p.2} =
      ∫ p, occupationIndicator (p, a) ∂ρ
    simpa only [occupationIndicator, indicator, mem_ofPred_eq, Pi.one_apply]
      using (integral_indicator_one (μ := ρ) hs).symm
  calc
    (∫ a in Ici (0 : ℝ), Real.exp (-r * a) * infectiousProbability m n σ γ a) =
        ∫ a : ℝ, Real.exp (-r * a) * infectiousProbability m n σ γ a := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro a ha
      rw [probability_zero_of_neg m n σ γ a hm hn hσ hγ (lt_of_not_ge ha), mul_zero]
    _ = ∫ a, ∫ p, G (p, a) ∂ρ := integral_congr_ae (ae_of_all _ hprob)
    _ = ∫ p, (∫ a : ℝ, G (p, a)) ∂ρ :=
      (integral_integral_swap (f := fun p a => G (p, a)) hG).symm
    _ = ∫ p, Real.exp (-r * p.1) * (1 - Real.exp (-r * p.2)) / r ∂ρ :=
      integral_congr_ae (hp.mono fun p hp => hinner p hp.2)
    _ = ((1 + r / (m * σ)) ^ m)⁻¹ *
        (1 - ((1 + r / (n * γ)) ^ n)⁻¹) / r := by
      change (∫ p : ℝ × ℝ,
        Real.exp (-r * p.1) * (1 - Real.exp (-r * p.2)) / r ∂μ.prod ν) = _
      rw [integral_div, integral_prod_mul (μ := μ) (ν := ν)
        (fun x : ℝ => Real.exp (-r * x)) (fun y : ℝ => 1 - Real.exp (-r * y))]
      have hi := integrable_exp_mul_gammaMeasure hn0 (mul_pos hn0 hγ)
        (t := -r) (by linarith [mul_pos hn0 hγ])
      rw [integral_sub (integrable_const 1) hi, integral_const]
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      rw [erlang_laplace m σ r hm hσ hr, erlang_laplace n γ r hn hγ hr]

private lemma generation_law (m n : ℕ) (σ γ r : ℝ)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hσ : 0 < σ) (hγ : 0 < γ) (hr : 0 < r) :
    let g : Measure ℝ := volume.withDensity
      (fun a => ENNReal.ofReal (γ * infectiousProbability m n σ γ a))
    IsProbabilityMeasure g ∧ Integrable (fun a => Real.exp (-r * a)) g ∧
      mgf id g (-r) = γ * (∫ a in Ici (0 : ℝ),
        Real.exp (-r * a) * infectiousProbability m n σ γ a) := by
  dsimp only
  obtain ⟨_, hi, he⟩ := occupation_integral m n σ γ hm hn hσ hγ
  have hnonneg (a : ℝ) : 0 ≤ γ * infectiousProbability m n σ γ a :=
    mul_nonneg hγ.le (probability_bounds m n σ γ a hm hn hσ hγ).1
  have hf : Measurable (fun a => ENNReal.ofReal (γ * infectiousProbability m n σ γ a)) :=
    ((probability_measurable m n σ γ hm hn hσ hγ).const_mul γ).ennreal_ofReal
  have hfin : ∀ᵐ a ∂volume, ENNReal.ofReal (γ * infectiousProbability m n σ γ a) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hmass : (∫ a : ℝ, γ * infectiousProbability m n σ γ a) = 1 := by
    rw [integral_const_mul, he]
    field_simp
  have hprob : IsProbabilityMeasure (volume.withDensity
      (fun a => ENNReal.ofReal (γ * infectiousProbability m n σ γ a))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hi.const_mul γ) (ae_of_all _ hnonneg), hmass]
    exact ENNReal.ofReal_one
  have hsupp : Function.support
      (fun a => Real.exp (-r * a) * infectiousProbability m n σ γ a) ⊆ Ici 0 := by
    intro a ha
    by_contra h
    have hz := probability_zero_of_neg m n σ γ a hm hn hσ hγ (lt_of_not_ge h)
    exact ha (by simp only [hz, mul_zero])
  have hw := weighted_integrable m n σ γ r hm hn hσ hγ hr
  rw [integrableOn_iff_integrable_of_support_subset hsupp] at hw
  have hwγ : Integrable
      (fun a => γ * infectiousProbability m n σ γ a * Real.exp (-r * a)) := by
    apply (hw.const_mul γ).congr
    exact ae_of_all _ fun _ => by ring
  have hkernel : Integrable (fun a => Real.exp (-r * a)) (volume.withDensity
      (fun a => ENNReal.ofReal (γ * infectiousProbability m n σ γ a))) := by
    rw [integrable_withDensity_iff_integrable_smul' hf hfin]
    simpa only [ENNReal.toReal_ofReal (hnonneg _), smul_eq_mul] using hwγ
  refine ⟨hprob, hkernel, ?_⟩
  rw [mgf, integral_withDensity_eq_integral_toReal_smul hf hfin]
  simp only [id_eq, ENNReal.toReal_ofReal (hnonneg _), smul_eq_mul]
  calc
    (∫ a : ℝ, γ * infectiousProbability m n σ γ a * Real.exp (-r * a)) =
        ∫ a : ℝ, γ * (Real.exp (-r * a) * infectiousProbability m n σ γ a) :=
      integral_congr_ae (ae_of_all _ fun _ => by ring)
    _ = γ * (∫ a : ℝ, Real.exp (-r * a) * infectiousProbability m n σ γ a) :=
      integral_const_mul _ _
    _ = γ * (∫ a in Ici (0 : ℝ),
        Real.exp (-r * a) * infectiousProbability m n σ γ a) := by
      congr 1
      apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
      intro a ha
      rw [probability_zero_of_neg m n σ γ a hm hn hσ hγ (lt_of_not_ge ha), mul_zero]

private lemma conversion_one_infectious (m : ℕ) (σ γ r : ℝ)
    (hγ : 0 < γ) (hr : 0 < r) :
    erlangGrowthConversion m 1 σ γ r =
      (1 + r / γ) * (1 + r / (m * σ)) ^ m := by
  have hb : 1 + r / γ ≠ 0 := by positivity
  have hd : 1 - (1 + r / γ)⁻¹ = (r / γ) / (1 + r / γ) := by
    field_simp
    ring
  unfold erlangGrowthConversion
  simp only [Nat.cast_one, one_mul, pow_one]
  rw [hd]
  field_simp

private lemma shape_limit (rate r : ℝ) :
    Tendsto (fun k : ℕ => (1 + r / (k * rate)) ^ k) atTop (𝓝 (Real.exp (r / rate))) := by
  convert Real.tendsto_one_add_div_pow_exp (r / rate) using 1
  ext k
  rw [div_mul_eq_div_div, div_right_comm]

private lemma fixed_period_limit (σ γ r : ℝ) (hγ : 0 < γ) (hr : 0 < r) :
    Tendsto (fun mn : ℕ × ℕ => erlangGrowthConversion mn.1 mn.2 σ γ r)
      (atTop ×ˢ atTop)
      (𝓝 (r / γ * Real.exp (r / σ) / (1 - Real.exp (-r / γ)))) := by
  have he : Real.exp (r / γ) ≠ 0 := (Real.exp_pos _).ne'
  have hd : 1 - (Real.exp (r / γ))⁻¹ ≠ 0 := by
    rw [← Real.exp_neg]
    have hx : - (r / γ) < 0 := neg_neg_of_pos (div_pos hr hγ)
    have hh : Real.exp (-(r / γ)) < 1 := by simpa using Real.exp_lt_exp.mpr hx
    linarith
  have hl := (shape_limit σ r).comp (tendsto_fst (g := (atTop : Filter ℕ)))
  have hi := ((shape_limit γ r).comp (tendsto_snd (f := (atTop : Filter ℕ)))).inv₀ he
  convert (tendsto_const_nhds.mul hl).div (tendsto_const_nhds.sub hi) hd using 1
  all_goals first | rfl | simp only [← Real.exp_neg, neg_div]

private lemma log_shape_strictMono (c : ℝ) (hc : 0 < c) :
    StrictMonoOn (fun x : ℝ => x * Real.log (1 + c / x)) (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun x : ℝ => x * Real.log (1 + c / x))
        (Real.log (1 + c / x) - c / (x + c)) x := by
    have hb : 1 + c / x ≠ 0 := by positivity
    convert (hasDerivAt_id x).mul
      (((hasDerivAt_const x (1 : ℝ)).add
        ((hasDerivAt_const x c).div (hasDerivAt_id x) hx.ne')).log hb) using 1
    · rfl
    · dsimp
      field_simp
      ring
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro x hx
    exact ((hd x hx).continuousAt).continuousWithinAt
  · intro x hx
    have hx0 : 0 < x := by simpa using hx
    rw [(hd x hx0).deriv]
    have hl := Real.lt_log_one_add_of_pos (div_pos hc hx0)
    have hbound : c / (x + c) < 2 * (c / x) / (c / x + 2) := by
      field_simp
      nlinarith
    linarith

private lemma latent_shape_strictMono (σ r : ℝ) (hσ : 0 < σ) (hr : 0 < r) :
    StrictMonoOn (fun k : ℕ => (1 + r / (k * σ)) ^ k) (Ici 1) := by
  intro k hk l hl hkl
  have hk0 : (0 : ℝ) < k := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk : 0 < k)
  have hl0 : (0 : ℝ) < l := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hl : 0 < l)
  have h := log_shape_strictMono (r / σ) (div_pos hr hσ) hk0 hl0
    (by exact_mod_cast hkl)
  have he (j : ℕ) : r / (j * σ) = (r / σ) / j := by
    rw [div_mul_eq_div_div, div_right_comm]
  have hp (j : ℕ) (hj : (0 : ℝ) < j) : 0 < (1 + r / (j * σ)) ^ j := by
    positivity
  apply (Real.log_lt_log_iff (hp k hk0) (hp l hl0)).mp
  simpa only [Real.log_pow, he] using h

private lemma conversion_denominator_pos (n : ℕ) (γ r : ℝ)
    (hn : 1 ≤ n) (hγ : 0 < γ) (hr : 0 < r) :
    0 < 1 - ((1 + r / (n * γ)) ^ n)⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hb : 1 < 1 + r / (n * γ) := by
    have := div_pos hr (mul_pos hn0 hγ)
    linarith
  have hp : 1 < (1 + r / (n * γ)) ^ n := one_lt_pow₀ hb (by omega)
  have hi : ((1 + r / (n * γ)) ^ n)⁻¹ < 1 := by
    exact (inv_lt_one₀ (by positivity)).mpr hp
  linarith

private lemma conversion_strictMono (n : ℕ) (σ γ r : ℝ)
    (hn : 1 ≤ n) (hσ : 0 < σ) (hγ : 0 < γ) (hr : 0 < r) :
    StrictMonoOn (fun k : ℕ => erlangGrowthConversion k n σ γ r) (Ici 1) := by
  intro k hk l hl hkl
  unfold erlangGrowthConversion
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (latent_shape_strictMono σ r hσ hr hk hl hkl) (div_pos hr hγ))
    (conversion_denominator_pos n γ r hn hγ hr)

private lemma no_latent_limit (m : ℕ) (γ r : ℝ) (hγ : 0 < γ) (hr : 0 < r) :
    Tendsto (fun s : ℝ => erlangGrowthConversion m 1 s γ r)
      atTop (𝓝 (1 + r / γ)) := by
  by_cases hm : m = 0
  · subst m
    simpa only [conversion_one_infectious 0 _ γ r hγ hr, pow_zero, mul_one]
      using (tendsto_const_nhds : Tendsto (fun _ : ℝ => 1 + r / γ) atTop (𝓝 (1 + r / γ)))
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast (Nat.pos_of_ne_zero hm)
    have hs : Tendsto (fun s : ℝ => r / (m * s)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hm0)
    have ht : Tendsto (fun s : ℝ => (1 + r / (m * s)) ^ m) atTop (𝓝 1) := by
      simpa only [add_zero, one_pow] using ((tendsto_const_nhds (x := (1 : ℝ))).add hs).pow m
    have h : Tendsto (fun s : ℝ => (1 + r / γ) * (1 + r / (m * s)) ^ m)
        atTop (𝓝 (1 + r / γ)) := by
      simpa only [mul_one] using (tendsto_const_nhds (x := 1 + r / γ)).mul ht
    simpa only [conversion_one_infectious m _ γ r hγ hr, add_zero, one_pow, mul_one] using h

private lemma doubling_time (r : ℝ) (hr : 0 < r) :
    0 < Real.log 2 / r ∧ Real.exp (r * (Real.log 2 / r)) = 2 := by
  refine ⟨div_pos (Real.log_pos (by norm_num)) hr, ?_⟩
  rw [mul_div_cancel₀ _ hr.ne', Real.exp_log (by norm_num)]

/-- **Reproduction number from growth with Erlang latent and infectious periods.** In a fully
susceptible population, independent latent and infectious periods have shapes `m ≥ 1`,
`n ≥ 1`, rates `m * σ`, `n * γ`, and means `1 / σ`, `1 / γ`, with `σ, γ > 0`.
Transmission occurs at constant rate `β > 0` throughout infectiousness. The positive growth
rate `r` is specified by the renewal Euler–Lotka equation `hgrowth`, the infection-age form
of growth of the disease-free linearization.

Expected total infectivity is `R₀ = β / γ`. The generation-interval density is
`γ * infectiousProbability m n σ γ`, and its Euler–Lotka reproduction number is `R₀`, equal
to `r / γ * (1 + r / (m * σ)) ^ m / (1 - (1 + r / (n * γ)) ^ (-n))`.
The reciprocal natural power below represents the negative integer power.
The exponential-period case agrees with the existing SEIR next-generation matrix.
At fixed means and growth rate, letting both shapes tend independently to infinity gives
the fixed-period conversion; letting `σ` tend to infinity with one infectious stage gives
the no-latency conversion. Increasing the latent shape increases both its conversion factor
and the implied reproduction number. The doubling time is `log 2 / r`.

The product measure in `infectiousProbability` encodes independence. Probability normalization
and integrability are conclusions, rather than extra assumptions about the generation law.
The gamma transforms are supplied by `ProbabilityTheory.mgf_gammaMeasure_of_lt`, and the
one-stage identification `R₀ = β / γ` by `SEIR.R0_eq`.

Sources: S. Sanche et al., "High contagiousness and rapid spread of severe acute respiratory
syndrome coronavirus 2", Emerging Infectious Diseases 26(7) (2020), 1470–1477, Results
("Estimating R0") and Appendix 2, https://doi.org/10.3201/eid2607.200282;
H. J. Wearing, P. Rohani and M. J. Keeling, "Appropriate models for the management of infectious
diseases", PLoS Medicine 2(7) (2005), e174, https://doi.org/10.1371/journal.pmed.0020174. -/
public theorem reproductionNumber_erlang (m n : ℕ) (β σ γ r : ℝ)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hβ : 0 < β) (hσ : 0 < σ) (hγ : 0 < γ) (hr : 0 < r)
    (hgrowth : β * (∫ a in Ici (0 : ℝ),
      Real.exp (-r * a) * infectiousProbability m n σ γ a) = 1) :
    let R₀ := β / γ
    let g : Measure ℝ := volume.withDensity
      (fun a => ENNReal.ofReal (γ * infectiousProbability m n σ γ a))
    let t_d := Real.log 2 / r
    IntegrableOn (infectiousProbability m n σ γ) (Ici 0) ∧
      (∫ a in Ici (0 : ℝ), β * infectiousProbability m n σ γ a) = R₀ ∧
      IsProbabilityMeasure g ∧
      Integrable (fun a => Real.exp (-r * a)) g ∧
      EulerLotka.reproductionNumber g r = R₀ ∧
      R₀ = erlangGrowthConversion m n σ γ r ∧
      (m = 1 → n = 1 →
        R₀ = (1 + r / σ) * (1 + r / γ) ∧
        NextGenerationMatrix.R0 !![0, β; 0, 0] !![σ, 0; -σ, γ] = R₀) ∧
      Tendsto (fun mn : ℕ × ℕ => erlangGrowthConversion mn.1 mn.2 σ γ r)
        (atTop ×ˢ atTop)
        (𝓝 (r / γ * Real.exp (r / σ) / (1 - Real.exp (-r / γ)))) ∧
      Tendsto (fun s : ℝ => erlangGrowthConversion m 1 s γ r)
        atTop (𝓝 (1 + r / γ)) ∧
      StrictMonoOn (fun k : ℕ => (1 + r / (k * σ)) ^ k) (Ici 1) ∧
      StrictMonoOn (fun k : ℕ => erlangGrowthConversion k n σ γ r) (Ici 1) ∧
      0 < t_d ∧ Real.exp (r * t_d) = 2
    := by
  dsimp only
  obtain ⟨_, hi, he⟩ := occupation_integral m n σ γ hm hn hσ hγ
  obtain ⟨hprob, hkernel, hmgf⟩ := generation_law m n σ γ r hm hn hσ hγ hr
  have hI : (∫ a in Ici (0 : ℝ),
      Real.exp (-r * a) * infectiousProbability m n σ γ a) = β⁻¹ :=
    eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hgrowth)
  have hR : EulerLotka.reproductionNumber (volume.withDensity
      (fun a => ENNReal.ofReal (γ * infectiousProbability m n σ γ a))) r = β / γ := by
    rw [EulerLotka.reproductionNumber, hmgf, hI]
    simp only [mul_inv_rev, inv_inv, div_eq_mul_inv]
  have hconv : β / γ = erlangGrowthConversion m n σ γ r := by
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
    set A : ℝ := (1 + r / (m * σ)) ^ m
    set D : ℝ := 1 - ((1 + r / (n * γ)) ^ n)⁻¹
    have hA : A ≠ 0 := by
      dsimp [A]
      positivity
    have hD : D ≠ 0 := (conversion_denominator_pos n γ r hn hγ hr).ne'
    rw [weighted_occupation_integral m n σ γ r hm hn hσ hγ hr] at hgrowth
    change β * (A⁻¹ * D / r) = 1 at hgrowth
    change β / γ = r / γ * A / D
    field_simp at hgrowth ⊢
    nlinarith [hgrowth]
  refine ⟨hi.integrableOn, ?_, hprob, hkernel, hR, hconv, ?_,
    fixed_period_limit σ γ r hγ hr, no_latent_limit m γ r hγ hr,
    latent_shape_strictMono σ r hσ hr, conversion_strictMono n σ γ r hn hσ hγ hr,
    (doubling_time r hr).1, (doubling_time r hr).2⟩
  · rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero, he]
    · simp only [div_eq_mul_inv, one_mul]
    · intro a ha
      exact probability_zero_of_neg m n σ γ a hm hn hσ hγ (lt_of_not_ge ha)
  · intro hm1 hn1
    subst m
    subst n
    refine ⟨hconv.trans ?_, SEIR.R0_eq hβ.le hσ hγ⟩
    simpa only [Nat.cast_one, one_mul, mul_one, pow_one, mul_comm]
      using conversion_one_infectious 1 σ γ r hγ hr


end WantedExt.Biology.ErlangReproductionNumberWanted
