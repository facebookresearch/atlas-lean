/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.WaningImmunityRecurrentVaccination
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Tests for the endemic threshold of a reinfection model with waning immunity and recurrent
vaccination.

* `Md`: point-mass laws (infectiousness `3` during an infectious period `2`, a fair choice between
  the curves `1` and `0`, doses exactly `4` apart). Values of `cumSusc`, `infSurv`, `vacSurv`
  (`P(T_V > 4) = 0` at the atom), `meanInfPeriod`, `meanVacPeriod`, `R0 = 6`, hazard integrals
  and both fluxes, `condMeanInf` (`3` during the infectious period, `0 / 0 = 0` after it),
  `forceOfInfection` of the profiles `1`, `a` and `P(T_I > a)` (all `6`), `biasedSusc` in closed
  form (no bias at force `0`, `E_1[σ(1)] < 1/2`), `dfeSusceptible`, `stationarySusc = 1/2`,
  `meanCumSusc t = t / 2`, `infectBeforeDose`, `meanExpBeforeDose`, `endemicFunction`,
  `endemicInfected` and `endemicSusceptible`; its curves are comonotone.
* A hazard integral against `(δ₁ + δ₃) / 2`, which weighs the atom at `3` by `2`.
* `Mi`: infectious periods `1` or `3` with infectiousness `2` at all ages, where
  `E[λ(2) | T_I > 2] = 2` while `E[λ(2)] / P(T_I > 2) = 4`.
* `M0`: all curves `0`, so `Σ = 0`; `x = 3` solves `F_e(x) = R₀` under `x / 0 = 0`, but its
  profiles are not an equilibrium (the reason for the hypothesis `Σ > 0` of
  `isEndemicEquilibrium_endemic`).
* The profile `P(T_V > a) / E[T_V]` of `Md` is not an equilibrium, since the atom of `T_V` breaks
  the boundary condition for `S` (the reason for the no-atom hypothesis); a flat infected profile
  and a susceptible profile without the factor `exp(-Λ ∫₀^a E_u[σ(u)] du)` are not equilibrium
  profiles either.
* `Mc`: an SIRS curve and a constant curve `1/2` that are not comonotone; SIRS curves with
  `T_R ∈ {1, 3}` are comonotone (`comonotone_of_sirs`).
* The convex order: reflexive, and `δ₂` is not below `δ₁`; `withVacLaw` changes only the dose
  law; for `σ = 1` and doses `m` apart, `Σ = 1` for every `m > 0`, so the monotonicity in
  `monotoneOn_stationarySusc_scale` is not strict.
* `MU`: uniform laws on `(0, 1]`, constant infectiousness `1` and susceptibility `1`; it satisfies
  `Admissible`, its disease-free equilibrium is checked clause by clause and also follows from
  `isEquilibrium_and_diseaseFree_iff`, it is not endemic, `Σ = 1`, and
  `exists_isEndemicEquilibrium_iff` applies to it.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

namespace DomainsTest.Biology.Epidemiology.WaningImmunityRecurrentVaccination

open Domains.Biology.Epidemiology.WaningImmunityRecurrentVaccination

/-- The fair coin on `Bool`. -/
noncomputable def coinLaw : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

theorem integral_coin (f : Bool → ℝ) : ∫ ω, f ω ∂coinLaw = (f true + f false) / 2 := by
  rw [coinLaw, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]
  ring

theorem integral_coin_prod (f : Bool × ℝ → ℝ) (t : ℝ) :
    ∫ p, f p ∂(coinLaw.prod (Measure.dirac t)) = (f (true, t) + f (false, t)) / 2 := by
  rw [coinLaw, Measure.prod_smul_left, Measure.add_prod, Measure.dirac_prod_dirac,
    Measure.dirac_prod_dirac, integral_smul_measure, integral_add_measure
    (integrable_dirac (by simp)) (integrable_dirac (by simp)), integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]
  ring

/-- A model with point-mass laws: infectiousness `3` during an infectious period `2`, a fair
choice between full susceptibility and full immunity forever, and doses exactly `4` apart. -/
noncomputable def Md : Model Unit Bool where
  infLaw := Measure.dirac ()
  inf := fun _ a => if a < 2 then 3 else 0
  infPeriod := fun _ => 2
  suscLaw := coinLaw
  susc := fun ω _ => if ω then 1 else 0
  vacLaw := Measure.dirac 4

/-! ### The cumulative susceptibility, survival functions and means -/

example (a : ℝ) : Md.cumSusc true a = a := by simp [Model.cumSusc, Md]

example (a : ℝ) : Md.cumSusc false a = 0 := by simp [Model.cumSusc, Md]

example : Md.infSurv 1 = 1 := by norm_num [Model.infSurv, Md]

example : Md.infSurv 2 = 0 := by norm_num [Model.infSurv, Md]

example : Md.vacSurv 3 = 1 := by norm_num [Model.vacSurv, Md]

/-- With an atom of `T_V` at `4`, `P(T_V > 4) = 0` although `P(T_V ≥ 4) = 1`. -/
example : Md.vacSurv 4 = 0 := by norm_num [Model.vacSurv, Md]

example : Md.meanInfPeriod = 2 := by simp [Model.meanInfPeriod, Md]

example : Md.meanVacPeriod = 4 := by simp [Model.meanVacPeriod, Md]

theorem R0_Md : Md.R0 = 6 := by
  have h : ∀ a : ℝ, (∫ θ, Md.inf θ a ∂Md.infLaw) = (Iio 2).indicator (fun _ => (3 : ℝ)) a := by
    intro a
    simp only [Md, integral_dirac, Set.indicator, Set.mem_Iio]
  simp only [Model.R0, h]
  rw [integral_indicator_const _ measurableSet_Iio, measureReal_restrict_apply measurableSet_Iio,
    show Iio (2 : ℝ) ∩ Ioi 0 = Ioo 0 2 by ext; simp [and_comm], measureReal_def, Real.volume_Ioo]
  norm_num

/-! ### Hazard integrals and fluxes -/

example (f : ℝ → ℝ) : hazardIntegral (Measure.dirac 4) f = f 4 := by
  simp [hazardIntegral]

example (I : ℝ → ℝ) : Md.recoveryFlux I = I 2 := by
  rw [Model.recoveryFlux, show Md.infLaw.map Md.infPeriod = Measure.dirac 2 by
    simp [Md, Measure.map_dirac' measurable_const]]
  simp [hazardIntegral]

example (S : ℝ → ℝ) : Md.vaccinationFlux S = S 4 := by
  simp [Model.vaccinationFlux, hazardIntegral, Md]

/-! ### Conditional mean infectiousness and the force of infection -/

theorem condMeanInf_Md (a : ℝ) : Md.condMeanInf a = if a < 2 then 3 else 0 := by
  by_cases h : a < 2
  · simp [Model.condMeanInf, Model.infSurv, Md, h]
  · simp [Model.condMeanInf, Model.infSurv, Md, h]

example : Md.condMeanInf 1 = 3 := by norm_num [condMeanInf_Md]

/-- After the infectious period, `E[λ(a) | T_I > a]` is `0 / 0 = 0`. -/
example : Md.condMeanInf 3 = 0 := by norm_num [condMeanInf_Md]

/-- The force of infection of the flat profile `I = 1` is `3 · 2`. -/
example : Md.forceOfInfection (fun _ => 1) = 6 := by
  have h : ∀ a, Md.condMeanInf a * 1 = (Iio 2).indicator (fun _ => (3 : ℝ)) a := by
    intro a
    rw [condMeanInf_Md, mul_one]
    simp [Set.indicator]
  simp only [Model.forceOfInfection, h]
  rw [integral_indicator_const _ measurableSet_Iio, measureReal_restrict_apply measurableSet_Iio,
    show Iio (2 : ℝ) ∩ Ioi 0 = Ioo 0 2 by ext; simp [and_comm], measureReal_def, Real.volume_Ioo]
  norm_num

/-! ### The biased mean susceptibility -/

theorem biasedSusc_Md (x a : ℝ) :
    Md.biasedSusc x a = exp (-(x * a)) / (exp (-(x * a)) + 1) := by
  rw [Model.biasedSusc, show Md.suscLaw = coinLaw from rfl, integral_coin, integral_coin]
  simp [Md, Model.cumSusc]
  field_simp

/-- Without infection pressure there is no bias: `E_a[σ(a)] = E[σ(a)] = 1/2`. -/
example (a : ℝ) : Md.biasedSusc 0 a = 1 / 2 := by
  rw [biasedSusc_Md]
  norm_num

/-- Under a positive force of infection, susceptible individuals of positive age are biased
towards the immune curve: `E_1[σ(1)] < 1/2`. -/
example : Md.biasedSusc 1 1 < 1 / 2 := by
  rw [biasedSusc_Md, mul_one]
  have h1 : exp (-1 : ℝ) < 1 := by
    calc exp (-1 : ℝ) < exp 0 := exp_lt_exp.2 (by norm_num)
      _ = 1 := exp_zero
  have h2 : 0 < exp (-1 : ℝ) + 1 := by positivity
  rw [div_lt_iff₀ h2]
  linarith

/-! ### The disease-free profile, `Σ` and `Φ` -/

example : Md.dfeSusceptible 1 = 1 / 4 := by
  norm_num [Model.dfeSusceptible, Model.vacSurv, Model.meanVacPeriod, Md]

example : Md.stationarySusc = 1 / 2 := by
  rw [Model.stationarySusc, show Md.suscLaw.prod Md.vacLaw = coinLaw.prod (Measure.dirac 4) from
    rfl, integral_coin_prod]
  simp [Md, Model.cumSusc, Model.meanVacPeriod]
  norm_num

example (t : ℝ) : Md.meanCumSusc t = t / 2 := by
  change ∫ a in (0 : ℝ)..t, ∫ ω, (if ω then (1 : ℝ) else 0) ∂coinLaw = t / 2
  simp_rw [integral_coin]
  simp
  ring

/-! ### The endemic function and profiles -/

theorem infectBeforeDose_Md (x : ℝ) : Md.infectBeforeDose x = (1 - exp (-(x * 4))) / 2 := by
  rw [Model.infectBeforeDose, show Md.suscLaw.prod Md.vacLaw = coinLaw.prod (Measure.dirac 4) from
    rfl, integral_coin_prod]
  simp [Md, Model.cumSusc]

theorem meanExpBeforeDose_Md (x : ℝ) :
    Md.meanExpBeforeDose x = ((∫ a in (0 : ℝ)..4, exp (-(x * a))) + 4) / 2 := by
  rw [Model.meanExpBeforeDose, show Md.suscLaw.prod Md.vacLaw = coinLaw.prod (Measure.dirac 4)
    from rfl, integral_coin_prod]
  simp [Md, Model.cumSusc]

example : Md.meanExpBeforeDose 0 = 4 := by
  rw [meanExpBeforeDose_Md]
  norm_num

theorem endemicFunction_Md (x : ℝ) :
    Md.endemicFunction x = 2 * x +
      x * (((∫ a in (0 : ℝ)..4, exp (-(x * a))) + 4) / 2) / ((1 - exp (-(x * 4))) / 2) := by
  rw [Model.endemicFunction, meanExpBeforeDose_Md, infectBeforeDose_Md]
  simp [Model.meanInfPeriod, Md]
  ring

example : Md.endemicInfected 3 1 = 1 / 2 := by
  rw [Model.endemicInfected, R0_Md]
  norm_num [Model.infSurv, Md]


example (x a : ℝ) : Md.endemicSusceptible x a =
    x / 6 / ((1 - exp (-(x * 4))) / 2) * Md.vacSurv a * ((exp (-(x * a)) + 1) / 2) := by
  rw [Model.endemicSusceptible, R0_Md, infectBeforeDose_Md,
    show Md.suscLaw = coinLaw from rfl, integral_coin]
  simp [Md, Model.cumSusc]

/-- The curves of `Md` (always `1`, always `0`) are comonotone. -/
example : Md.Comonotone := by
  intro ω ω' a b _ hb h
  cases ω <;> cases ω'
  · simp [Md]
  · simp [Md, Model.cumSusc] at h
    linarith
  · simp [Md]
  · simp [Md]

/-! ### `Σ = 0`: a root of `F_e` that is not an endemic equilibrium

When every curve is `0`, `E[1 - e^{-x φ(T_V)}] = 0`, so `F_e(x) = x E[T_I]` under `x / 0 = 0`
and `x = 3` solves `F_e(x) = R₀ = 6`; the candidate profiles fail the boundary condition for `I`.
This is why `isEndemicEquilibrium_endemic` asks `Σ > 0`. -/

/-- `Md` with immune curves only. -/
noncomputable def M0 : Model Unit Bool := { Md with susc := fun _ _ => 0 }

example : M0.stationarySusc = 0 := by
  simp [Model.stationarySusc, M0, Model.cumSusc]

example : M0.endemicFunction 3 = M0.R0 := by
  rw [show M0.R0 = Md.R0 from rfl, R0_Md, Model.endemicFunction,
    show M0.infectBeforeDose 3 = 0 by simp [Model.infectBeforeDose, M0, Model.cumSusc]]
  simp [Model.meanInfPeriod, M0, Md]
  norm_num

theorem not_isEquilibrium_M0 :
    ¬ M0.IsEquilibrium (M0.endemicInfected 3) (M0.endemicSusceptible 3) := by
  intro h
  have h1 := h.infected_boundary
  have hb : ∀ x a, M0.biasedSusc x a = 0 := fun x a => by simp [Model.biasedSusc, M0]
  simp only [hb, zero_mul, integral_zero, mul_zero] at h1
  rw [Model.endemicInfected, show M0.R0 = Md.R0 from rfl, R0_Md] at h1
  norm_num [Model.infSurv, M0, Md] at h1

example : ¬ M0.IsEndemicEquilibrium (M0.endemicInfected 3) (M0.endemicSusceptible 3) :=
  fun h => not_isEquilibrium_M0 h.1

/-! ### An atom of `T_V` breaks the disease-free profile

With doses exactly `4` apart, the profile `P(T_V > a) / E[T_V]` fails the boundary condition
for `S`: `S(0) = 1/4` but the vaccination flux is `S(4) / P(T_V ≥ 4) = 0`. This is why
`VacAdmissible` asks for a law without atoms. -/

example : ¬ Md.IsEquilibrium (fun _ => 0) Md.dfeSusceptible := by
  intro h
  have h1 := h.susceptible_boundary
  rw [show Md.recoveryFlux (fun _ => 0) = 0 by simp [Model.recoveryFlux, hazardIntegral],
    show Md.vaccinationFlux Md.dfeSusceptible = Md.dfeSusceptible 4 by
      simp [Model.vaccinationFlux, hazardIntegral, Md]] at h1
  norm_num [Model.dfeSusceptible, Model.vacSurv, Model.meanVacPeriod, Md] at h1

/-! ### Comonotone and non-comonotone curves -/

/-- `Md` with an SIRS curve of immune period `1` and a constant curve `1/2`. -/
noncomputable def Mc : Model Unit Bool :=
  { Md with susc := fun ω a => if ω then (if 1 ≤ a then 1 else 0) else 1 / 2 }

/-- The curves of `Mc` cross: `φ_true(2) ≤ 2 < 4 = φ_false(8)` but `σ_true(2) = 1 > 1/2`. -/
example : ¬ Mc.Comonotone := by
  intro hc
  have hle : Mc.cumSusc true 2 ≤ 2 := by
    have hi : IntervalIntegrable (Mc.susc true) volume 0 2 := by
      refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' ?_ (ae_of_all _ fun u => ?_)
      · exact (Measurable.ite measurableSet_Ici measurable_const
          measurable_const).aestronglyMeasurable
      · change ‖if 1 ≤ u then (1 : ℝ) else 0‖ ≤ 1
        split_ifs <;> norm_num
    have := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 2) hi
      (intervalIntegrable_const (c := (1 : ℝ))) fun u _ => by
        change (if 1 ≤ u then (1 : ℝ) else 0) ≤ 1
        split_ifs <;> norm_num
    simpa [Model.cumSusc] using this
  have h8 : Mc.cumSusc false 8 = 4 := by
    simp [Model.cumSusc, Mc]
    norm_num
  have := hc false true 8 2 (by norm_num) (by norm_num) (by linarith)
  norm_num [Mc] at this

/-- Curves `1_{a ≥ T_R}` with `T_R = 1` or `3` are comonotone. -/
example : ({ Md with susc := fun ω a => if (if ω then (1 : ℝ) else 3) ≤ a then 1 else 0 } :
    Model Unit Bool).Comonotone :=
  Model.comonotone_of_sirs (TR := fun ω => if ω then 1 else 3) fun _ _ _ => rfl

/-! ### The convex order and changes of the dose law -/

example : ¬ Model.ConvexOrderLE (Measure.dirac 2) (Measure.dirac 1) := by
  intro h
  have := h id (convexOn_id (convex_Ici 0)) (integrable_dirac (by simp))
    (integrable_dirac (by simp))
  norm_num at this

example (ν : Measure ℝ) : Model.ConvexOrderLE ν ν := fun _ _ _ _ => le_rfl

example (ν : Measure ℝ) : (Md.withVacLaw ν).vacLaw = ν ∧ (Md.withVacLaw ν).suscLaw = coinLaw ∧
    (Md.withVacLaw ν).infPeriod = Md.infPeriod := ⟨rfl, rfl, rfl⟩

/-- `Md` with full susceptibility. -/
noncomputable def M1 : Model Unit Bool := { Md with susc := fun _ _ => 1 }

/-- For `σ = 1`, `Σ = 1` for doses `m` apart whatever `m > 0`: the monotonicity of
`monotoneOn_stationarySusc_scale` is not strict. -/
example {m : ℝ} (hm : 0 < m) :
    (M1.withVacLaw ((Measure.dirac (1 : ℝ)).map fun t => m * t)).stationarySusc = 1 := by
  rw [Measure.map_dirac' (f := fun t : ℝ => m * t) (by fun_prop), mul_one,
    Model.stationarySusc, Model.meanVacPeriod]
  have e : (M1.withVacLaw (Measure.dirac m)).suscLaw = coinLaw := rfl
  have e' : (M1.withVacLaw (Measure.dirac m)).vacLaw = Measure.dirac m := rfl
  rw [e, e', integral_coin_prod, integral_dirac]
  have hc : ∀ ω, (M1.withVacLaw (Measure.dirac m)).cumSusc ω m = m := fun ω => by
    simp [Model.cumSusc, Model.withVacLaw, M1]
  rw [hc, hc]
  field_simp
  ring

/-! ### An admissible model

Uniform laws on `(0, 1]` for the infectious period and the time between two doses, constant
infectiousness `1` during the infectious period and full susceptibility: the standing hypotheses
are satisfiable, the disease-free equilibrium exists, and `Σ = 1`. -/

/-- A model with uniform laws, satisfying `Model.Admissible`. -/
noncomputable def MU : Model ℝ Unit where
  infLaw := volume.restrict (Ioc 0 1)
  inf := fun θ a => if a < max θ 0 then 1 else 0
  infPeriod := fun θ => max θ 0
  suscLaw := Measure.dirac ()
  susc := fun _ _ => 1
  vacLaw := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Ioc]⟩

theorem admissible_MU : MU.Admissible where
  suscAdmissible := ⟨inferInstanceAs (IsProbabilityMeasure (Measure.dirac ())),
    measurable_const, fun _ _ => zero_le_one, fun _ _ => le_rfl, fun _ => monotoneOn_const⟩
  isProbabilityMeasure_infLaw := inferInstanceAs (IsProbabilityMeasure (volume.restrict _))
  measurable_infPeriod := measurable_id.max measurable_const
  infPeriod_nonneg := fun θ => le_max_right θ 0
  integrable_infPeriod :=
    (continuous_id.max continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  infPeriod_noAtom := fun t => by
    change volume.restrict (Ioc 0 1) {θ : ℝ | max θ 0 = t} = 0
    rw [Measure.restrict_apply' measurableSet_Ioc]
    refine measure_mono_null (fun θ hθ => ?_) (Real.volume_singleton (a := t))
    obtain ⟨h1, h2⟩ := hθ
    change max θ 0 = t at h1
    rw [max_eq_left h2.1.le] at h1
    exact h1
  measurable_inf := Measurable.ite (measurableSet_lt measurable_snd
    (measurable_fst.max measurable_const)) measurable_const measurable_const
  inf_nonneg := fun θ a => by
    change 0 ≤ (if a < max θ 0 then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  inf_eq_zero := fun θ a h => by
    change max θ 0 ≤ a at h
    change (if a < max θ 0 then (1 : ℝ) else 0) = 0
    simp [not_lt.2 h]
  integrable_inf := by
    have hb : Integrable (fun p : ℝ × ℝ => (Iio (1 : ℝ)).indicator (fun _ => (1 : ℝ)) p.2)
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioi 0))) := by
      refine Integrable.comp_snd ?_ _
      refine (integrable_indicator_iff measurableSet_Iio).2 (integrableOn_const ?_)
      rw [Measure.restrict_apply measurableSet_Iio]
      exact ((measure_mono (show Iio (1 : ℝ) ∩ Ioi 0 ⊆ Ioo 0 1 from
        fun a ha => ⟨ha.2, ha.1⟩)).trans_lt measure_Ioo_lt_top).ne
    refine Integrable.mono' hb (Measurable.ite (measurableSet_lt measurable_snd
      (measurable_fst.max measurable_const)) measurable_const
      measurable_const).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1)))] with p hp
    change ‖if p.2 < max p.1 0 then (1 : ℝ) else 0‖ ≤ (Iio (1 : ℝ)).indicator (fun _ => 1) p.2
    split_ifs with h
    · have : p.2 < 1 := lt_of_lt_of_le h (max_le hp.2 zero_le_one)
      simp [Set.indicator, this]
    · simp only [norm_zero]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  vacAdmissible := by
    refine ⟨inferInstanceAs (IsProbabilityMeasure (volume.restrict _)), ?_, fun t => ?_, ?_⟩
    · change volume.restrict (Ioc (0 : ℝ) 1) (Iio 0) = 0
      rw [Measure.restrict_apply measurableSet_Iio]
      convert measure_empty (μ := (volume : Measure ℝ))
      ext a
      simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      linarith
    · change volume.restrict (Ioc (0 : ℝ) 1) {t} = 0
      exact le_antisymm ((Measure.restrict_le_self _).trans Real.volume_singleton.le) bot_le
    · exact continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- The disease-free equilibrium of `MU`. -/
example : MU.IsEquilibrium (fun _ => 0) MU.dfeSusceptible :=
  ((Model.isEquilibrium_and_diseaseFree_iff admissible_MU).2 fun _ _ => ⟨rfl, rfl⟩).1

/-- Constant susceptibility is deterministic, so the threshold `R₀ Σ > 1` is exact for `MU`. -/
example : (∃ I S, MU.IsEndemicEquilibrium I S) ↔ 1 < MU.R0 * MU.stationarySusc :=
  Model.exists_isEndemicEquilibrium_iff admissible_MU
    (Model.comonotone_of_deterministic admissible_MU.suscAdmissible fun _ _ _ _ => rfl)

example : MU.stationarySusc = 1 := by
  have hφ : ∀ ω t, MU.cumSusc ω t = t := fun ω t => by simp [Model.cumSusc, MU]
  have hE : MU.meanVacPeriod = 1 / 2 := by
    change ∫ t in Ioc (0 : ℝ) 1, t = 1 / 2
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  rw [Model.stationarySusc]
  simp only [hφ]
  change (∫ p : Unit × ℝ, p.2 ∂((Measure.dirac ()).prod (volume.restrict (Ioc (0 : ℝ) 1)))) /
    MU.meanVacPeriod = 1
  rw [Measure.dirac_prod, integral_map (by fun_prop) measurable_snd.aestronglyMeasurable]
  change MU.meanVacPeriod / MU.meanVacPeriod = 1
  rw [hE]
  norm_num

/-! ### Laws with atoms of mass below one -/

/-- For `ρ = (δ₁ + δ₃) / 2`, the hazard integral weighs `f(3)` by `1 / P(T ≥ 3) = 2`. -/
example (f : ℝ → ℝ) :
    hazardIntegral ((2⁻¹ : ℝ≥0∞) • (Measure.dirac 1 + Measure.dirac 3)) f = f 1 / 2 + f 3 := by
  have h1 : ((2⁻¹ : ℝ≥0∞) • (Measure.dirac (1 : ℝ) + Measure.dirac 3)).real (Ici 1) = 1 := by
    simp [measureReal_def, Measure.dirac_apply', ENNReal.inv_two_add_inv_two]
  have h3 : ((2⁻¹ : ℝ≥0∞) • (Measure.dirac (1 : ℝ) + Measure.dirac 3)).real (Ici 3) = 1 / 2 := by
    simp [measureReal_def, Measure.dirac_apply', ENNReal.toReal_inv]
  rw [hazardIntegral, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac, h1, h3]
  simp [ENNReal.toReal_inv]
  ring

/-- Infection histories with infectious periods `1` or `3` and infectiousness `2` at all ages
(also after the infectious period, so that `E[λ(a) | T_I > a]` differs from `E[λ(a)] / P(T_I > a)`
there). -/
noncomputable def Mi : Model Bool Unit where
  infLaw := coinLaw
  inf := fun _ _ => 2
  infPeriod := fun θ => if θ then 1 else 3
  suscLaw := Measure.dirac ()
  susc := fun _ _ => 1
  vacLaw := Measure.dirac 4

example : Mi.infSurv 2 = 1 / 2 := by
  have hs : {θ : Bool | (2 : ℝ) < Mi.infPeriod θ} = {false} := by
    ext θ
    cases θ <;> norm_num [Mi]
  rw [Model.infSurv, hs, show Mi.infLaw = coinLaw from rfl, coinLaw]
  simp [measureReal_def, ENNReal.toReal_inv]

example : Mi.condMeanInf 2 = 2 := by
  have hs : {θ : Bool | (2 : ℝ) < Mi.infPeriod θ} = {false} := by
    ext θ
    cases θ <;> norm_num [Mi]
  rw [Model.condMeanInf, Model.infSurv, hs, show Mi.infLaw = coinLaw from rfl, coinLaw]
  simp [Mi, measureReal_def, Measure.dirac_apply', ENNReal.toReal_inv]

/-- The force of infection of the profile `I(a) = a` in `Md` is `∫₀² 3 a da = 6`. -/
example : Md.forceOfInfection (fun a => a) = 6 := by
  have h : ∀ a, Md.condMeanInf a * a = (Iio 2).indicator (fun a => 3 * a) a := by
    intro a
    rw [condMeanInf_Md]
    by_cases ha : a < 2 <;> simp [Set.indicator, ha]
  simp only [Model.forceOfInfection, h]
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    show Iio (2 : ℝ) ∩ Ioi 0 = Ioo 0 2 by ext; simp [and_comm], ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const_mul,
    integral_id]
  norm_num

/-! ### Each clause of `IsEquilibrium` is used -/

/-- A flat infected profile is not of the form `I(0) P(T_I > a)` in `Md`. -/
example (S : ℝ → ℝ) : ¬ Md.IsEquilibrium (fun _ => 1) S := by
  intro h
  have := h.infected_eq 3 (by norm_num)
  norm_num [Model.infSurv, Md] at this

theorem forceOfInfection_infSurv_Md : Md.forceOfInfection Md.infSurv = 6 := by
  have h : ∀ a, Md.condMeanInf a * Md.infSurv a = (Iio 2).indicator (fun _ => (3 : ℝ)) a := by
    intro a
    rw [condMeanInf_Md]
    rcases lt_or_ge a 2 with ha | ha
    · have hs : Md.infSurv a = 1 := by simp [Model.infSurv, Md, ha]
      simp [Set.indicator, ha, hs]
    · simp [Set.indicator, not_lt.2 ha]
  simp only [Model.forceOfInfection, h]
  rw [integral_indicator_const _ measurableSet_Iio, measureReal_restrict_apply measurableSet_Iio,
    show Iio (2 : ℝ) ∩ Ioi 0 = Ioo 0 2 by ext; simp [and_comm], measureReal_def, Real.volume_Ioo]
  norm_num

/-- With `I = P(T_I > ·)` the force of infection is `6`, so a susceptible profile without the
factor `exp(-Λ ∫₀^a E_u[σ(u)] du)` is not an equilibrium profile. -/
example : ¬ Md.IsEquilibrium Md.infSurv Md.vacSurv := by
  intro h
  have h1 := h.susceptible_eq 1 (by norm_num)
  rw [forceOfInfection_infSurv_Md] at h1
  have hv1 : Md.vacSurv 1 = 1 := by norm_num [Model.vacSurv, Md]
  have hv0 : Md.vacSurv 0 = 1 := by norm_num [Model.vacSurv, Md]
  rw [hv1, hv0, one_mul, one_mul] at h1
  have hpos : 0 < ∫ u in (0 : ℝ)..1, Md.biasedSusc 6 u := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun u _ => ?_) zero_lt_one
    · refine Continuous.intervalIntegrable ?_ _ _
      rw [show Md.biasedSusc 6 = fun u => exp (-(6 * u)) / (exp (-(6 * u)) + 1) from
        funext (biasedSusc_Md 6)]
      exact Continuous.div (by fun_prop) (by fun_prop) fun u => by positivity
    · rw [biasedSusc_Md]
      positivity
  have : exp (-(6 * ∫ u in (0 : ℝ)..1, Md.biasedSusc 6 u)) < 1 := by
    rw [exp_lt_one_iff]
    linarith
  linarith

theorem vacSurv_MU {a : ℝ} (ha : 0 ≤ a) : MU.vacSurv a = max (1 - a) 0 := by
  change (volume.restrict (Ioc (0 : ℝ) 1)).real (Ioi a) = _
  rw [measureReal_restrict_apply measurableSet_Ioi]
  rcases le_total a 1 with h | h
  · rw [show Ioi a ∩ Ioc (0 : ℝ) 1 = Ioc a 1 by
      ext x
      simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
      constructor
      · rintro ⟨h1, -, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨h1, lt_of_le_of_lt ha h1, h3⟩, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), max_eq_left (by linarith)]
  · rw [show Ioi a ∩ Ioc (0 : ℝ) 1 = ∅ by
      ext x
      simp only [mem_inter_iff, mem_Ioi, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
      intro h1 _ h3
      linarith, max_eq_right (by linarith)]
    simp

/-- The disease-free equilibrium of `MU`, checked clause by clause: `I = 0` and
`S(a) = 2 P(T_V > a)`. -/
example : MU.IsEquilibrium (fun _ => 0) (fun a => 2 * MU.vacSurv a) := by
  have hΛ : MU.forceOfInfection (fun _ => 0) = 0 := by simp [Model.forceOfInfection]
  have hv0 : MU.vacSurv 0 = 1 := by rw [vacSurv_MU le_rfl]; norm_num
  have hmeas : Measurable MU.vacSurv := Antitone.measurable fun x y hxy =>
    measureReal_mono (Ioi_subset_Ioi hxy) (measure_ne_top (volume.restrict (Ioc (0 : ℝ) 1)) _)
  refine ⟨le_rfl, by rw [hv0]; norm_num, fun a _ => by simp, fun a _ => ?_, by simp [hΛ],
    ?_, integrableOn_zero, ?_, ?_⟩
  · simp only [hΛ, zero_mul, neg_zero, exp_zero, mul_one, hv0]
  · have hrec : MU.recoveryFlux (fun _ => 0) = 0 := by
      simp [Model.recoveryFlux, hazardIntegral]
    rw [hrec, zero_add, hv0, Model.vaccinationFlux, hazardIntegral]
    change 2 * 1 = ∫ a, 2 * MU.vacSurv a / (volume.restrict (Ioc (0 : ℝ) 1)).real (Ici a)
      ∂(volume.restrict (Ioc (0 : ℝ) 1))
    have hne : ∀ᵐ a ∂(volume.restrict (Ioc (0 : ℝ) 1)), a ≠ 1 := by
      rw [ae_iff]
      simp only [ne_eq, not_not, ofPred_eq_eq_singleton]
      exact le_antisymm ((Measure.restrict_le_self _).trans Real.volume_singleton.le) bot_le
    have hae : ∀ᵐ a ∂(volume.restrict (Ioc (0 : ℝ) 1)),
        2 * MU.vacSurv a / (volume.restrict (Ioc (0 : ℝ) 1)).real (Ici a) = 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with a ha ha1
      have hlt : a < 1 := lt_of_le_of_ne ha.2 ha1
      rw [vacSurv_MU ha.1.le, max_eq_left (by linarith),
        measureReal_restrict_apply measurableSet_Ici,
        show Ici a ∩ Ioc (0 : ℝ) 1 = Icc a 1 by
          ext x
          simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
          constructor
          · rintro ⟨h1, -, h3⟩
            exact ⟨h1, h3⟩
          · rintro ⟨h1, h3⟩
            exact ⟨h1, lt_of_lt_of_le ha.1 h1, h3⟩,
        measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      field_simp [show (1 - a) ≠ 0 by linarith]
    rw [integral_congr_ae hae]
    simp
  · refine Integrable.mono' (g := (Ioc (0 : ℝ) 1).indicator fun _ => 2) ?_
      (measurable_const.mul hmeas).aestronglyMeasurable ?_
    · refine (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const ?_)
      rw [Measure.restrict_apply measurableSet_Ioc]
      exact ((measure_mono inter_subset_left).trans_lt measure_Ioc_lt_top).ne
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a (ha : 0 < a)
      rw [vacSurv_MU ha.le]
      by_cases h1 : a ≤ 1
      · rw [Set.indicator_of_mem (show a ∈ Ioc (0 : ℝ) 1 from ⟨ha, h1⟩),
          max_eq_left (by linarith), Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_right (by linarith)]
        simp only [mul_zero, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => by norm_num) _
  · simp only [integral_zero, zero_add]
    have hcongr : ∀ a ∈ Ioi (0 : ℝ),
        2 * MU.vacSurv a = (Ioc (0 : ℝ) 1).indicator (fun a => 2 * (1 - a)) a := by
      intro a (ha : 0 < a)
      rw [vacSurv_MU ha.le]
      by_cases h1 : a ≤ 1
      · rw [Set.indicator_of_mem (show a ∈ Ioc (0 : ℝ) 1 from ⟨ha, h1⟩),
          max_eq_left (by linarith)]
      · rw [Set.indicator_of_notMem (show a ∉ Ioc (0 : ℝ) 1 from fun h => h1 h.2),
          max_eq_right (by linarith), mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      show Ioc (0 : ℝ) 1 ∩ Ioi 0 = Ioc 0 1 from inter_eq_left.2 Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const
        (continuous_id'.intervalIntegrable 0 1), integral_id]
    norm_num

/-- The disease-free profile is not endemic. -/
example (S : ℝ → ℝ) : ¬ MU.IsEndemicEquilibrium (fun _ => 0) S := fun h => lt_irrefl 0 h.2

end DomainsTest.Biology.Epidemiology.WaningImmunityRecurrentVaccination
