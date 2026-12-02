/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Domains.Biology.Biophysics.MembraneCable

/-!
# Debye–Hückel capacitance of a planar diffuse layer

A dilute electrolyte fills `x ≥ 0`, with constant permittivity `ε > 0`, Boltzmann constant
`kB > 0`, absolute temperature `T > 0`, elementary charge `e > 0` and bulk number concentrations
`ν i * c₀ ≥ 0`.
The bulk is electroneutral (`∑ i, z i * ν i * c₀ = 0`) but contains charged species
(`∑ i, (z i)² * ν i * c₀ > 0`). The small-voltage condition `|z i * e * ψD| ≪ kB * T`
motivates linearization; it is not an exact inequality used in the proofs.

Write `ℓ = λ_D` for the Debye length and `κ = 1 / ℓ` for its inverse. The equation `ψ'' = κ² ψ` has
just one bounded solution on the half-line with `ψ 0 = ψD`. Its diffuse charge per unit area
is the integral of `ρ = -ε ψ''`; the opposite charge sits on the electrode. The differential
capacitance per unit area is `ε / ℓ`, as for parallel plates separated by `ℓ`. These results
are exact for the linearized model, not for arbitrary voltages in the nonlinear model.
The real-valued formulas below are total; their extensions outside this regime need not model
an electrolyte.

Source: M. Z. Bazant, *10.626 Electrochemical Energy Systems*, MIT OpenCourseWare, Spring 2014,
Lecture 25, “Diffuse double layer structure”, §§1–1.1, equations (2)–(6).
-/

@[expose] public section

namespace Domains.Chemistry.Electrochemistry.DebyeHueckelCapacitance

open Filter MeasureTheory Set Topology

/-- Screening length `ℓ = √(ε kB T / ∑ᵢ (zᵢ e)² νᵢ c₀)` for a finite set of ion species.
The charge numbers `z` are signed integers and `νᵢ c₀` are bulk number concentrations. The
physical ratio is positive; the total formula is zero for zero denominator or nonpositive ratio. -/
noncomputable def debyeLength {ι : Type*} [Fintype ι] (ε kB T e c₀ : ℝ)
    (z : ι → ℤ) (ν : ι → ℝ) : ℝ :=
  Real.sqrt (ε * kB * T / ∑ i, ((z i : ℝ) * e) ^ 2 * ν i * c₀)

/-- Excess potential `ψD exp(-x / ℓ)`, for all real inputs. It describes the electrolyte for
`x ≥ 0` and `ℓ > 0`; at `ℓ = 0` the total formula is constant, not a screening profile. -/
noncomputable def diffusePotential (ψD ℓ x : ℝ) : ℝ := ψD * Real.exp (-x / ℓ)

/-- Electrode charge per unit area `σ = ε ψD / ℓ`. For `ℓ > 0` it is opposite to the integrated
diffuse charge. The linearized electrolyte uses `ε, ℓ > 0`; the total formula is zero at `ℓ = 0`. -/
noncomputable def surfaceChargeDensity (ε ψD ℓ : ℝ) : ℝ := ε * ψD / ℓ

/-- Differential capacitance per unit area `C_D = ε / ℓ`, independent of voltage in the
linearized model (`ε, ℓ > 0`). The quotient is defined for all reals, including zero length. -/
noncomputable def debyeCapacitance (ε ℓ : ℝ) : ℝ := ε / ℓ

/-- With positive permittivity, Boltzmann constant, temperature and elementary charge, a positive
charge-number-weighted concentration `∑ᵢ zᵢ² νᵢ c₀` gives a strictly positive screening length. -/
theorem debyeLength_pos {ι : Type*} [Fintype ι] {ε kB T e c₀ : ℝ} {z : ι → ℤ} {ν : ι → ℝ}
    (hε : 0 < ε) (hkB : 0 < kB) (hT : 0 < T) (he : 0 < e)
    (hions : 0 < ∑ i, (z i : ℝ) ^ 2 * ν i * c₀) : 0 < debyeLength ε kB T e c₀ z ν := by
  apply Real.sqrt_pos.2 <| div_pos (mul_pos (mul_pos hε hkB) hT) ?_
  convert mul_pos (sq_pos_of_pos he) hions using 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- For every real `x`, the potential has slope `-(ψD / ℓ) exp(-x / ℓ)`. This also holds for
the total extension at `ℓ = 0`, where the slope is zero. -/
theorem hasDerivAt_diffusePotential (ψD ℓ x : ℝ) :
    HasDerivAt (diffusePotential ψD ℓ) (-(ψD / ℓ) * Real.exp (-x / ℓ)) x := by
  have h : HasDerivAt (fun t : ℝ ↦ -t / ℓ) (-1 / ℓ) x := (hasDerivAt_id x).neg.div_const ℓ
  exact (h.exp.const_mul ψD).congr_deriv (by ring)

/-- The second derivative is `ψ(x) / ℓ²` for all real `x`, `ψD` and `ℓ`; at zero length both
sides vanish. On `x ≥ 0` with `ℓ > 0`, this identity is the electrolyte's Poisson–Boltzmann
equation in the small-voltage linearization. -/
theorem hasDerivAt_deriv_diffusePotential (ψD ℓ x : ℝ) :
    HasDerivAt (deriv (diffusePotential ψD ℓ)) (diffusePotential ψD ℓ x / ℓ ^ 2) x := by
  have h : deriv (diffusePotential ψD ℓ) = diffusePotential (-(ψD / ℓ)) ℓ :=
    funext fun t ↦ (hasDerivAt_diffusePotential ψD ℓ t).deriv
  rw [h]
  exact (hasDerivAt_diffusePotential _ _ _).congr_deriv (by unfold diffusePotential; ring)

/-- The potential equals the prescribed surface voltage at `x = 0`, for every real length. -/
@[simp] theorem diffusePotential_zero (ψD ℓ : ℝ) : diffusePotential ψD ℓ 0 = ψD := by
  simp [diffusePotential]

/-- For positive screening length and any surface voltage, the potential tends to zero in the
bulk (`x → +∞`). -/
theorem tendsto_diffusePotential (ψD : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Tendsto (diffusePotential ψD ℓ) atTop (𝓝 0) := by
  unfold diffusePotential
  have h := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hℓ))
  simpa [Function.comp_def, neg_div] using h.const_mul ψD

open MathlibExt.Biology.Biophysics.MembraneCable in
/-- A bounded solution of `ψ'' = ψ / ℓ²` on `x ≥ 0`, with `ℓ > 0` and `ψ 0 = ψD`, agrees with
the diffuse potential everywhere on that half-line. Both derivative hypotheses are within the
half-line, so at zero only right derivatives are required; no bound on `ψ'` is assumed. -/
theorem eq_diffusePotential_of_bounded {ψ ψ' : ℝ → ℝ} {ψD ℓ : ℝ} (hℓ : 0 < ℓ)
    (h₀ : ψ 0 = ψD) (hb : ∃ M, ∀ x, 0 ≤ x → |ψ x| ≤ M)
    (h₁ : ∀ x ≥ 0, HasDerivWithinAt ψ (ψ' x) (Ici 0) x)
    (h₂ : ∀ x ≥ 0, HasDerivWithinAt ψ' (ψ x / ℓ ^ 2) (Ici 0) x) :
    ∀ x ≥ 0, ψ x = diffusePotential ψD ℓ x := by
  have hc : IsSteadyState (ℓ ^ 2) 1 (Ici 0) ψ (fun x ↦ -ψ' x) :=
    ⟨fun x hx ↦ by simpa using h₁ x hx, fun x hx ↦ (h₂ x hx).fun_neg⟩
  intro x hx
  simpa [lengthConstant, Real.sqrt_sq hℓ.le, h₀, diffusePotential, neg_div] using
    ((hc.eq_exp_of_bounded (sq_pos_of_pos hℓ) one_pos hb).2 x hx).1

/-- Gauss's law at the electrode gives `-ε ψ'(0) = σ`, for all real parameters in the total
formulas (physically, `ε, ℓ > 0`). The sign is for electrode, not electrolyte, charge. -/
theorem surfaceChargeDensity_eq_flux (ε ψD ℓ : ℝ) :
    -ε * deriv (diffusePotential ψD ℓ) 0 = surfaceChargeDensity ε ψD ℓ := by
  rw [(hasDerivAt_diffusePotential ψD ℓ 0).deriv]
  simp [surfaceChargeDensity, mul_div_assoc]

/-- For fixed real `ε, ℓ`, the derivative of electrode charge with respect to surface voltage
at every `ψD` is `ε / ℓ`. For `ε, ℓ > 0` this is the parallel-plate capacitance per unit area. -/
theorem hasDerivAt_surfaceChargeDensity (ε ℓ ψD : ℝ) :
    HasDerivAt (fun v ↦ surfaceChargeDensity ε v ℓ) (debyeCapacitance ε ℓ) ψD := by
  simpa [surfaceChargeDensity, debyeCapacitance] using ((hasDerivAt_id ψD).const_mul ε).div_const ℓ

/-- In the electrolyte (`x ≥ 0`) at positive length, the absolute potential is bounded by the
absolute surface voltage. Thus the exponential solution satisfies the uniqueness hypothesis. -/
theorem abs_diffusePotential_le (ψD : ℝ) {ℓ x : ℝ} (hℓ : 0 < ℓ) (hx : 0 ≤ x) :
    |diffusePotential ψD ℓ x| ≤ |ψD| := by
  rw [diffusePotential, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _) <|
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) hℓ.le)

/-- Diffuse volume charge density `ρ(x) = -ε ψ''(x)` from Poisson's equation for the explicit
linearized potential. Defined on the whole line; the physical electrolyte occupies `x ≥ 0`
with `ε, ℓ > 0`. This is not the charge per unit area on the electrode. -/
noncomputable def diffuseChargeDensity (ε ψD ℓ x : ℝ) : ℝ :=
  -ε * deriv (deriv (diffusePotential ψD ℓ)) x

private theorem diffuseChargeDensity_eq_exp (ε ψD ℓ : ℝ) :
    diffuseChargeDensity ε ψD ℓ = fun x ↦ (-ε * ψD / ℓ ^ 2) * Real.exp (-ℓ⁻¹ * x) := by
  funext x
  rw [diffuseChargeDensity, (hasDerivAt_deriv_diffusePotential ψD ℓ x).deriv, diffusePotential,
    show -x / ℓ = -ℓ⁻¹ * x by ring]
  ring

/-- At positive screening length the diffuse volume charge density is integrable on the closed
half-line, for any permittivity and surface voltage. -/
theorem integrableOn_diffuseChargeDensity (ε ψD : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IntegrableOn (diffuseChargeDensity ε ψD ℓ) (Ici 0) := by
  rw [diffuseChargeDensity_eq_exp, integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hℓ)) 0).const_mul _

/-- At positive length the integrated diffuse charge per unit area is `q = -ε ψD / ℓ`, the
negative of the electrode charge, for every real `ε` and `ψD`. -/
theorem integral_diffuseChargeDensity (ε ψD : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ x in Ici 0, diffuseChargeDensity ε ψD ℓ x = -surfaceChargeDensity ε ψD ℓ := by
  rw [diffuseChargeDensity_eq_exp, integral_Ici_eq_integral_Ioi, integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hℓ))]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div, inv_inv, surfaceChargeDensity]
  field_simp

/-- For positive length, the derivative of integrated *diffuse* charge with respect to surface
voltage is `-C_D` at every voltage and for every `ε`. In particular `C_D = -dq/dψD`. -/
theorem hasDerivAt_integral_diffuseChargeDensity (ε ψD : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    HasDerivAt (fun v ↦ ∫ x in Ici 0, diffuseChargeDensity ε v ℓ x) (-debyeCapacitance ε ℓ) ψD := by
  simp_rw [integral_diffuseChargeDensity ε _ hℓ]
  exact (hasDerivAt_surfaceChargeDensity ε ℓ ψD).fun_neg

/-- **Debye–Hückel capacitance of a diffuse double layer.** Let the screening length `ℓ` be
positive. Suppose `ψ(0) = ψD`, `ψ` is bounded on `x ≥ 0`, its first two derivatives there are
`ψ'` and `ψ / ℓ²` (one-sided at zero), and the electrolyte charge density is `ρ = -ε ψ''`.
Then `ψ = ψD exp(-x / ℓ)` on the half-line, the diffuse charge per unit area is
`∫₀^∞ ρ = -ε ψD / ℓ`, and its voltage derivative along the bounded profiles is `-ε / ℓ`.
Thus the differential electrode capacitance is `ε / ℓ`. Mathematically `ε` and `ψD` may be
arbitrary; the physical interpretation assumes positive permittivity and small voltage. -/
theorem debye_hueckel_double_layer_capacitance {ψ ψ' ρ : ℝ → ℝ} {ε ψD ℓ : ℝ} (hℓ : 0 < ℓ)
    (h₀ : ψ 0 = ψD) (hb : ∃ M, ∀ x, 0 ≤ x → |ψ x| ≤ M)
    (h₁ : ∀ x ≥ 0, HasDerivWithinAt ψ (ψ' x) (Ici 0) x)
    (h₂ : ∀ x ≥ 0, HasDerivWithinAt ψ' (ψ x / ℓ ^ 2) (Ici 0) x)
    (hρ : ∀ x ≥ 0, ρ x = -ε * derivWithin ψ' (Ici 0) x) :
    (∀ x ≥ 0, ψ x = diffusePotential ψD ℓ x) ∧
      (∫ x in Ici 0, ρ x) = -surfaceChargeDensity ε ψD ℓ ∧
      HasDerivAt (fun v ↦ ∫ x in Ici 0, diffuseChargeDensity ε v ℓ x)
        (-debyeCapacitance ε ℓ) ψD := by
  have hψ := eq_diffusePotential_of_bounded hℓ h₀ hb h₁ h₂
  refine ⟨hψ, ?_, hasDerivAt_integral_diffuseChargeDensity ε ψD hℓ⟩
  calc ∫ x in Ici 0, ρ x = ∫ x in Ici 0, diffuseChargeDensity ε ψD ℓ x := by
         apply setIntegral_congr_fun measurableSet_Ici
         intro x hx
         rw [hρ x hx, (h₂ x hx).derivWithin (uniqueDiffOn_Ici 0 x hx), hψ x hx,
           diffuseChargeDensity, (hasDerivAt_deriv_diffusePotential ψD ℓ x).deriv]
       _ = _ := integral_diffuseChargeDensity ε ψD hℓ

/-- **Debye–Hückel capacitance of a dilute, electroneutral electrolyte.** Suppose `ε`, `kB`, `T`
and `e` are positive. The bulk concentrations `νᵢ c₀` are nonnegative, the bulk charge vanishes,
and `∑ᵢ zᵢ² νᵢ c₀ > 0`. Then the screening length `ℓ` computed from these species is positive.
If `ψ(0) = ψD`, `ψ` is bounded and satisfies `ψ'' = ψ / ℓ²` on the half-line (right derivatives
at zero), and `ρ = -ε ψ''` there, then `ψ(x) = ψD exp(-x / ℓ)`, the integrated diffuse charge
is `-ε ψD / ℓ`, and its voltage derivative along the bounded profiles is `-ε / ℓ`.
Nonnegativity and electroneutrality describe the bulk from which the linearized equation is
obtained; once that equation is assumed, they are not needed to solve it. The small-voltage
condition motivates the linearization rather than imposing a numerical cutoff. -/
theorem debye_hueckel_capacitance_of_electrolyte {ι : Type*} [Fintype ι]
    {ε kB T e c₀ ψD : ℝ} {z : ι → ℤ} {ν : ι → ℝ} {ψ ψ' ρ : ℝ → ℝ}
    (hε : 0 < ε) (hkB : 0 < kB) (hT : 0 < T) (he : 0 < e)
    (_hbulk : ∀ i, 0 ≤ ν i * c₀) (_hneutral : ∑ i, (z i : ℝ) * (ν i * c₀) = 0)
    (hions : 0 < ∑ i, (z i : ℝ) ^ 2 * ν i * c₀)
    (h₀ : ψ 0 = ψD) (hb : ∃ M, ∀ x, 0 ≤ x → |ψ x| ≤ M)
    (h₁ : ∀ x ≥ 0, HasDerivWithinAt ψ (ψ' x) (Ici 0) x)
    (h₂ : ∀ x ≥ 0, HasDerivWithinAt ψ' (ψ x / debyeLength ε kB T e c₀ z ν ^ 2) (Ici 0) x)
    (hρ : ∀ x ≥ 0, ρ x = -ε * derivWithin ψ' (Ici 0) x) :
    let ℓ := debyeLength ε kB T e c₀ z ν
    0 < ℓ ∧ (∀ x ≥ 0, ψ x = diffusePotential ψD ℓ x) ∧
      (∫ x in Ici 0, ρ x) = -surfaceChargeDensity ε ψD ℓ ∧
      HasDerivAt (fun v ↦ ∫ x in Ici 0, diffuseChargeDensity ε v ℓ x)
        (-debyeCapacitance ε ℓ) ψD := by
  have hℓ := debyeLength_pos hε hkB hT he hions
  exact ⟨hℓ, debye_hueckel_double_layer_capacitance hℓ h₀ hb h₁ h₂ hρ⟩

section Scaling

variable {ι : Type*} [Fintype ι] (ε kB T e c₀ : ℝ) (z : ι → ℤ) (ν : ι → ℝ) {s : ℝ}

/-- Multiplying the common bulk concentration by `s > 0` divides the screening length by `√s`.
All other parameters, including the species ratios, are fixed; no sign assumptions on them are
needed for the total formula. -/
theorem debyeLength_scale_concentration (hs : 0 < s) :
    debyeLength ε kB T e (s * c₀) z ν = debyeLength ε kB T e c₀ z ν / Real.sqrt s := by
  unfold debyeLength
  simp_rw [mul_left_comm _ s, ← Finset.mul_sum]
  rw [div_mul_eq_div_div_swap, Real.sqrt_div' _ hs.le]

/-- Multiplying permittivity by `s > 0` multiplies the screening length by `√s`, with the other
parameters fixed. This algebraic identity also holds outside the physical regime. -/
theorem debyeLength_scale_permittivity (hs : 0 < s) :
    debyeLength (s * ε) kB T e c₀ z ν = Real.sqrt s * debyeLength ε kB T e c₀ z ν := by
  unfold debyeLength
  rw [mul_assoc s ε kB, mul_assoc s (ε * kB) T, mul_div_assoc, Real.sqrt_mul hs.le]

/-- Multiplying the common bulk concentration by `s > 0` multiplies the differential capacitance
by `√s`, at fixed permittivity, temperature, charge numbers and species ratios. The remaining
parameters can be arbitrary in the total formulas. -/
theorem debyeCapacitance_scale_concentration (hs : 0 < s) :
    debyeCapacitance ε (debyeLength ε kB T e (s * c₀) z ν) =
      Real.sqrt s * debyeCapacitance ε (debyeLength ε kB T e c₀ z ν) := by
  rw [debyeLength_scale_concentration ε kB T e c₀ z ν hs]
  unfold debyeCapacitance
  rw [div_div_eq_mul_div, mul_comm ε, mul_div_assoc]

/-- Multiplying permittivity by `s > 0` multiplies the differential capacitance by `√s`, taking
into account the change in screening length. All other parameters are fixed but arbitrary. -/
theorem debyeCapacitance_scale_permittivity (hs : 0 < s) :
    debyeCapacitance (s * ε) (debyeLength (s * ε) kB T e c₀ z ν) =
      Real.sqrt s * debyeCapacitance ε (debyeLength ε kB T e c₀ z ν) := by
  rw [debyeLength_scale_permittivity ε kB T e c₀ z ν hs]
  unfold debyeCapacitance
  set ℓ := debyeLength ε kB T e c₀ z ν
  calc s * ε / (Real.sqrt s * ℓ) = Real.sqrt s * (Real.sqrt s * ε) / (Real.sqrt s * ℓ) := by
         rw [← mul_assoc, Real.mul_self_sqrt hs.le]
       _ = _ := by rw [mul_div_mul_left _ _ (Real.sqrt_pos.2 hs).ne', mul_div_assoc]

end Scaling

end Domains.Chemistry.Electrochemistry.DebyeHueckelCapacitance
