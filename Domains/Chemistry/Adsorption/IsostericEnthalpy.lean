/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Isosteric enthalpy of adsorption

Fix a loading and let `p T` be its equilibrium pressure in one fixed unit. The isosteric
enthalpy is `R` times the slope of `log p` against reciprocal temperature; the isosteric
heat has the opposite sign. Two isotherms at the same loading give a secant, not in general
the slope at either measurement. It equals a local slope somewhere between the measurements
under the mean value hypotheses, and at every interior temperature for an affine log-pressure
law in reciprocal temperature.

The expressions below are total on the reals. Their physical interpretation uses a positive
gas constant, positive absolute temperatures and pressures, a differentiable equilibrium
isostere for the local slope, and distinct temperatures for the secant. Identifying this
slope with a thermodynamic adsorption enthalpy assumes an ideal gas phase and negligible
molar volume of the adsorbed phase; those approximations are not derived here.

Reference: A. Nuhnen and C. Janiak, “A practical guide to calculate the isosteric heat/enthalpy
of adsorption via adsorption isotherms in metal–organic frameworks, MOFs”, *Dalton Transactions*
49 (2020), 10295–10307, [Eq. (1)](https://doi.org/10.1039/D0DT01784A).
-/

@[expose] public section

namespace Domains.Chemistry.Adsorption.IsostericEnthalpy

/-- `R` times the derivative of log pressure with respect to reciprocal temperature at fixed
loading. Physically `R`, `T`, and `p T` are positive and the pressure is differentiable at `T`.
If `u ↦ Real.log (p (1 / u))` is not differentiable at `1 / T`, `deriv` is `0`, so the enthalpy
is `0`. At `T = 0` the derivative is taken at `0` because `1 / 0 = 0`. For all pressures,
`Real.log 0 = 0` and `Real.log x = Real.log |x|`. -/
noncomputable def isostericEnthalpy (R : ℝ) (p : ℝ → ℝ) (T : ℝ) : ℝ :=
  R * deriv (fun u => Real.log (p (1 / u))) (1 / T)

/-- The negative of `isostericEnthalpy` at fixed loading. Physically `R`, `T`, and `p T` are
positive and the pressure is differentiable at `T`. If `u ↦ Real.log (p (1 / u))` is not
differentiable at `1 / T`, `deriv` is `0`, so the heat is `0`. At `T = 0` the reciprocal
temperature is `1 / 0 = 0`. For all pressures, `Real.log 0 = 0` and `Real.log x = Real.log |x|`. -/
noncomputable def isostericHeat (R : ℝ) (p : ℝ → ℝ) (T : ℝ) : ℝ :=
  -isostericEnthalpy R p T

/-- The two-point estimate `R * (Real.log p₂ - Real.log p₁) / (1 / T₂ - 1 / T₁)`.
A physical estimate uses `R > 0`, distinct positive temperatures, and positive equilibrium
pressures at the same loading in a common unit. If `T₁ = T₂`, the estimate is `0` because
`x / 0 = 0`. A zero temperature has reciprocal `1 / 0 = 0`, and pressures are interpreted using
`Real.log 0 = 0` and `Real.log x = Real.log |x|`. -/
noncomputable def secantIsostericEnthalpy (R T₁ T₂ p₁ p₂ : ℝ) : ℝ :=
  R * (Real.log p₂ - Real.log p₁) / (1 / T₂ - 1 / T₁)

/-- The two-point heat estimate `-(R * (Real.log p₂ - Real.log p₁) / (1 / T₂ - 1 / T₁))`.
A physical estimate uses `R > 0`, distinct positive temperatures, and positive equilibrium
pressures at the same loading in a common unit. If `T₁ = T₂`, the heat estimate is `0` because
`x / 0 = 0`. A zero temperature has reciprocal `1 / 0 = 0`, and pressures are interpreted using
`Real.log 0 = 0` and `Real.log x = Real.log |x|`. -/
noncomputable def secantIsostericHeat (R T₁ T₂ p₁ p₂ : ℝ) : ℝ :=
  -secantIsostericEnthalpy R T₁ T₂ p₁ p₂

/-- Swapping the two measurements leaves the secant unchanged, even at equal temperatures. -/
theorem secantIsostericEnthalpy_swap (R T₁ T₂ p₁ p₂ : ℝ) :
    secantIsostericEnthalpy R T₂ T₁ p₂ p₁ = secantIsostericEnthalpy R T₁ T₂ p₁ p₂ := by
  unfold secantIsostericEnthalpy
  rw [← neg_sub (Real.log p₂) (Real.log p₁), ← neg_sub (1 / T₂) (1 / T₁), mul_neg, neg_div_neg_eq]

/-- For positive temperature and pressure, if the fixed-loading pressure has derivative `p'`
at `T`, then log pressure has derivative `-(T² p' / p T)` at reciprocal temperature `1/T`. -/
theorem hasDerivAt_log_pressure_reciprocal {p : ℝ → ℝ} {T p' : ℝ}
    (hT : 0 < T) (hp : 0 < p T) (hd : HasDerivAt p p' T) :
    HasDerivAt (fun u => Real.log (p (1 / u))) (-(T ^ 2 * p' / p T)) (1 / T) := by
  have hlog := hd.log hp.ne'
  have houter : HasDerivAt (fun t => Real.log (p t)) (p' / p T) (T⁻¹)⁻¹ := by
    simpa only [inv_inv] using hlog
  have h := houter.comp T⁻¹ (hasDerivAt_inv (inv_ne_zero hT.ne'))
  simpa only [one_div, Function.comp_def, inv_pow, inv_inv, mul_neg, div_mul_eq_mul_div,
    mul_comm p' (T ^ 2)] using h

/-- For any real `R`, positive `T` and `p T`, and pressure derivative `p'` at `T`, the
fixed-loading enthalpy is `-R T² (p' / p T)`. Physically `R > 0`. -/
theorem isostericEnthalpy_eq_pressure_deriv (R : ℝ) {T p' : ℝ} {p : ℝ → ℝ}
    (hT : 0 < T) (hp : 0 < p T) (hd : HasDerivAt p p' T) :
    isostericEnthalpy R p T = -R * T ^ 2 * (p' / p T) := by
  rw [isostericEnthalpy, (hasDerivAt_log_pressure_reciprocal hT hp hd).deriv]
  ring

/-- If pressure is positive and differentiable at a positive temperature, differentiating
log pressure with respect to `T` gives the same enthalpy after multiplication by `-R T²`.
The identity allows any real `R`, including the physical case `R > 0`. -/
theorem isostericEnthalpy_eq_log_deriv (R : ℝ) {T : ℝ} {p : ℝ → ℝ}
    (hT : 0 < T) (hp : 0 < p T) (hd : DifferentiableAt ℝ p T) :
    isostericEnthalpy R p T = -R * T ^ 2 * deriv (fun t => Real.log (p t)) T := by
  rw [(hd.hasDerivAt.log hp.ne').deriv, isostericEnthalpy_eq_pressure_deriv R hT hp hd.hasDerivAt]

/-- For any real `R`, positive `T` and `p T`, and pressure derivative `p'` at `T`, the
fixed-loading heat is `R T² (p' / p T)`. Physically `R > 0`. -/
theorem isostericHeat_eq_pressure_deriv (R : ℝ) {T p' : ℝ} {p : ℝ → ℝ}
    (hT : 0 < T) (hp : 0 < p T) (hd : HasDerivAt p p' T) :
    isostericHeat R p T = R * T ^ 2 * (p' / p T) := by
  simp [isostericHeat, isostericEnthalpy_eq_pressure_deriv R hT hp hd]

/-- A positive pressure-unit factor `c` leaves the enthalpy unchanged at a positive temperature
where pressure is positive and differentiable. This holds for every real `R`. -/
theorem isostericEnthalpy_const_mul (R : ℝ) {T c : ℝ} {p : ℝ → ℝ}
    (hc : 0 < c) (hT : 0 < T) (hp : 0 < p T) (hd : DifferentiableAt ℝ p T) :
    isostericEnthalpy R (fun t => c * p t) T = isostericEnthalpy R p T := by
  rw [isostericEnthalpy_eq_pressure_deriv R (p := fun t => c * p t) hT (mul_pos hc hp)
    (hd.hasDerivAt.const_mul c),
    isostericEnthalpy_eq_pressure_deriv R hT hp hd.hasDerivAt]
  rw [mul_div_mul_left _ _ hc.ne']

/-- A positive pressure-unit factor leaves the heat unchanged for every real `R` at a positive
`T` where the fixed-loading pressure is positive and differentiable. -/
theorem isostericHeat_const_mul (R : ℝ) {T c : ℝ} {p : ℝ → ℝ}
    (hc : 0 < c) (hT : 0 < T) (hp : 0 < p T) (hd : DifferentiableAt ℝ p T) :
    isostericHeat R (fun t => c * p t) T = isostericHeat R p T := by
  simp only [isostericHeat, isostericEnthalpy_const_mul R hc hT hp hd]

/-- Rescaling two positive pressures by the same positive factor leaves the enthalpy secant
unchanged, for any real `R`, `T₁`, `T₂`. Only distinct positive temperatures give a physical
secant, with `R > 0`. -/
theorem secantIsostericEnthalpy_const_mul (R T₁ T₂ : ℝ) {c p₁ p₂ : ℝ}
    (hc : 0 < c) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    secantIsostericEnthalpy R T₁ T₂ (c * p₁) (c * p₂) = secantIsostericEnthalpy R T₁ T₂ p₁ p₂ := by
  simp [secantIsostericEnthalpy, Real.log_mul hc.ne' hp₁.ne', Real.log_mul hc.ne' hp₂.ne']

/-- For positive temperatures and pressures the secant is `-R log(p₂/p₁) T₁T₂ / (T₂-T₁)`.
The algebra holds even at equal temperatures by totalized division. The physical estimate uses
`R > 0`, distinct positive temperatures, and positive equilibrium pressures at the same loading,
expressed in one common unit. -/
theorem secantIsostericEnthalpy_eq_log_ratio (R : ℝ) {T₁ T₂ p₁ p₂ : ℝ}
    (h₁ : 0 < T₁) (h₂ : 0 < T₂) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    secantIsostericEnthalpy R T₁ T₂ p₁ p₂ =
      -R * Real.log (p₂ / p₁) * (T₁ * T₂) / (T₂ - T₁) := by
  rw [secantIsostericEnthalpy, Real.log_div hp₂.ne' hp₁.ne', div_sub_div 1 1 h₂.ne' h₁.ne']
  simp only [one_mul, mul_one, div_div_eq_mul_div]
  rw [← neg_sub T₂ T₁, div_neg]
  ring

/-- At fixed loading, a positive pressure derivative at positive `R`, `T`, and pressure
implies negative adsorption enthalpy and positive isosteric heat. -/
theorem exothermic_sign {R T p' : ℝ} {p : ℝ → ℝ} (hR : 0 < R) (hT : 0 < T)
    (hp : 0 < p T) (hd : HasDerivAt p p' T) (hs : 0 < p') :
    isostericEnthalpy R p T < 0 ∧ 0 < isostericHeat R p T := by
  have h : 0 < R * T ^ 2 * (p' / p T) := by positivity
  rw [isostericEnthalpy_eq_pressure_deriv R hT hp hd, isostericHeat_eq_pressure_deriv R hT hp hd]
  simpa only [neg_mul, neg_lt_zero] using And.intro h h

private theorem reciprocal_mem_Icc {a b u : ℝ} (hb : 0 < b)
    (hu : u ∈ Set.Icc (1 / b) (1 / a)) : 1 / u ∈ Set.Icc a b := by
  have hu₀ := lt_of_lt_of_le (one_div_pos.mpr hb) hu.1
  constructor
  · simpa only [one_div_one_div] using one_div_le_one_div_of_le hu₀ hu.2
  · simpa only [one_div_one_div] using one_div_le_one_div_of_le (one_div_pos.mpr hb) hu.1

private theorem reciprocal_mem_Ioo {a b u : ℝ} (hb : 0 < b)
    (hu : u ∈ Set.Ioo (1 / b) (1 / a)) : 1 / u ∈ Set.Ioo a b := by
  have hu₀ := lt_trans (one_div_pos.mpr hb) hu.1
  constructor
  · simpa only [one_div_one_div] using one_div_lt_one_div_of_lt hu₀ hu.2
  · simpa only [one_div_one_div] using one_div_lt_one_div_of_lt (one_div_pos.mpr hb) hu.1

/-- For `0 < T₁ < T₂`, if the fixed-loading pressure is continuous and positive on the closed
interval and differentiable on its interior, the two-isotherm secant enthalpy equals the local
enthalpy at some strictly intermediate temperature. The result holds for every real `R`. -/
theorem exists_isostericEnthalpy_eq_secant (R : ℝ) {T₁ T₂ : ℝ} {p : ℝ → ℝ}
    (h₁ : 0 < T₁) (h₁₂ : T₁ < T₂) (hc : ContinuousOn p (Set.Icc T₁ T₂))
    (hp : ∀ t ∈ Set.Icc T₁ T₂, 0 < p t) (hd : DifferentiableOn ℝ p (Set.Ioo T₁ T₂)) :
    ∃ t ∈ Set.Ioo T₁ T₂,
      secantIsostericEnthalpy R T₁ T₂ (p T₁) (p T₂) = isostericEnthalpy R p t := by
  let f := fun u : ℝ => Real.log (p (1 / u))
  have h₂ := h₁.trans h₁₂
  have hi : ContinuousOn (fun u : ℝ => 1 / u) (Set.Icc (1 / T₂) (1 / T₁)) :=
    continuousOn_const.div continuousOn_id fun _ hu => ((one_div_pos.mpr h₂).trans_le hu.1).ne'
  have hf : ContinuousOn f (Set.Icc (1 / T₂) (1 / T₁)) :=
    (hc.log fun t ht => (hp t ht).ne').comp hi fun _ => reciprocal_mem_Icc h₂
  have hdf (u : ℝ) (hu : u ∈ Set.Ioo (1 / T₂) (1 / T₁)) : HasDerivAt f (deriv f u) u := by
    have ht := reciprocal_mem_Ioo h₂ hu
    have hdp := (hd _ ht).differentiableAt (Ioo_mem_nhds ht.1 ht.2)
    have h := hasDerivAt_log_pressure_reciprocal (h₁.trans ht.1)
      (hp _ (Set.mem_Icc_of_Ioo ht)) hdp.hasDerivAt
    rw [one_div_one_div] at h
    exact h.differentiableAt.hasDerivAt
  obtain ⟨u, hu, hs⟩ := exists_hasDerivAt_eq_slope f (deriv f)
    (one_div_lt_one_div_of_lt h₁ h₁₂) hf hdf
  refine ⟨1 / u, reciprocal_mem_Ioo h₂ hu, ?_⟩
  change _ = R * deriv f (1 / (1 / u))
  rw [one_div_one_div, hs, secantIsostericEnthalpy, ← mul_div_assoc]
  simp only [f, one_div_one_div]
  rw [← neg_sub (Real.log (p T₂)) (Real.log (p T₁)), ← neg_sub (1 / T₂) (1 / T₁),
    mul_neg, neg_div_neg_eq]

private theorem enthalpy_of_affine_germ (R : ℝ) {T a b : ℝ} {p : ℝ → ℝ}
    (h : (fun u : ℝ => Real.log (p (1 / u))) =ᶠ[nhds (1 / T)] (fun u => a + b * u)) :
    isostericEnthalpy R p T = R * b := by
  have hd := (((hasDerivAt_id' (1 / T)).const_mul b).const_add a).congr_of_eventuallyEq h
  simp only [isostericEnthalpy, hd.deriv, mul_one]

private theorem secant_of_affine_endpoints (R : ℝ) {T₁ T₂ p₁ p₂ a b : ℝ} (h : T₁ ≠ T₂)
    (h₁ : Real.log p₁ = a + b * (1 / T₁)) (h₂ : Real.log p₂ = a + b * (1 / T₂)) :
    secantIsostericEnthalpy R T₁ T₂ p₁ p₂ = R * b := by
  have hn : 1 / T₂ - 1 / T₁ ≠ 0 :=
    sub_ne_zero.mpr (by simpa only [one_div, ne_eq, inv_inj] using h.symm)
  rw [secantIsostericEnthalpy, h₁, h₂, div_eq_iff hn]
  ring

/-- If log pressure is `a + b/T` throughout `[T₁,T₂]` with `0 < T₁ < T₂`, then at every
strictly interior temperature the local enthalpy equals the endpoint secant, and both are
`R b`. Only the interval law is needed, not an extrapolation beyond the measurements. The
identity uses the all-real log; its physical interpretation requires positive pressures and `R`. -/
theorem secant_eq_enthalpy_of_affine_log (R : ℝ) {T₁ T₂ t a b : ℝ} {p : ℝ → ℝ}
    (h₁ : 0 < T₁) (ht : t ∈ Set.Ioo T₁ T₂)
    (h : ∀ s ∈ Set.Icc T₁ T₂, Real.log (p s) = a + b * (1 / s)) :
    secantIsostericEnthalpy R T₁ T₂ (p T₁) (p T₂) = isostericEnthalpy R p t ∧
      isostericEnthalpy R p t = R * b := by
  have h₁₂ := ht.1.trans ht.2
  have hsec := secant_of_affine_endpoints R h₁₂.ne (h _ ⟨le_rfl, h₁₂.le⟩)
    (h _ ⟨h₁₂.le, le_rfl⟩)
  have hloc : isostericEnthalpy R p t = R * b := by
    apply enthalpy_of_affine_germ R (a := a)
    have hu := Icc_mem_nhds (one_div_lt_one_div_of_lt (h₁.trans ht.1) ht.2)
      (one_div_lt_one_div_of_lt h₁ ht.1)
    filter_upwards [hu] with u hu
    simpa only [one_div_one_div] using h _ (reciprocal_mem_Icc (h₁.trans h₁₂) hu)
  exact ⟨hsec.trans hloc.symm, hloc⟩

private theorem log_vantHoff (R : ℝ) {p₀ ΔH t : ℝ} (hp₀ : 0 < p₀) :
    Real.log (p₀ * Real.exp (ΔH / (R * t))) = Real.log p₀ + (ΔH / R) * (1 / t) := by
  rw [Real.log_mul hp₀.ne' (Real.exp_ne_zero _), Real.log_exp, mul_one_div, div_mul_eq_div_div]

/-- Suppose `R` and `p₀` are positive and the isostere is `p₀ exp(ΔH/(R T))` at positive
temperatures. Its local isosteric enthalpy equals `ΔH` at every positive `T`, with no
restriction on the sign of `ΔH` or on the pressure law outside the physical domain. -/
theorem isostericEnthalpy_vantHoff {R p₀ ΔH T : ℝ} {p : ℝ → ℝ} (hR : 0 < R)
    (hp₀ : 0 < p₀) (hT : 0 < T) (hp : ∀ t, 0 < t → p t = p₀ * Real.exp (ΔH / (R * t))) :
    isostericEnthalpy R p T = ΔH := by
  calc
    isostericEnthalpy R p T = R * (ΔH / R) := by
      apply enthalpy_of_affine_germ R (a := Real.log p₀)
      filter_upwards [eventually_gt_nhds (one_div_pos.mpr hT)] with u hu
      rw [hp _ (one_div_pos.mpr hu), log_vantHoff R hp₀, one_div_one_div]
    _ = ΔH := mul_div_cancel₀ _ hR.ne'

/-- If `R` and `p₀` are positive and the pressure follows `p₀ exp(ΔH/(R T))` at positive
temperatures, the two-isotherm enthalpy estimate equals `ΔH` at any two distinct positive
temperatures, in either order. No sign condition on `ΔH` is required. -/
theorem secantIsostericEnthalpy_vantHoff {R p₀ ΔH T₁ T₂ : ℝ} {p : ℝ → ℝ} (hR : 0 < R)
    (hp₀ : 0 < p₀) (h₁ : 0 < T₁) (h₂ : 0 < T₂) (hne : T₁ ≠ T₂)
    (hp : ∀ t, 0 < t → p t = p₀ * Real.exp (ΔH / (R * t))) :
    secantIsostericEnthalpy R T₁ T₂ (p T₁) (p T₂) = ΔH := by
  have hlog (t : ℝ) (ht : 0 < t) : Real.log (p t) = Real.log p₀ + (ΔH / R) * (1 / t) := by
    rw [hp t ht, log_vantHoff R hp₀]
  rw [secant_of_affine_endpoints R hne (hlog _ h₁) (hlog _ h₂), mul_div_cancel₀ _ hR.ne']

end Domains.Chemistry.Adsorption.IsostericEnthalpy
