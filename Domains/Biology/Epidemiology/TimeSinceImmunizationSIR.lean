/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.McKendrickVonFoerster
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time-since-immunization SIR model with several vaccines

Colombo and Garavello structure the immunity acquired by recovery or by vaccination by the time
`τ` elapsed since it was acquired. With susceptible and infected populations `S(t)`, `I(t)`,
the density `R(t, τ)` of individuals who recovered at time `t - τ` (`τ ∈ [0, T_R]`) and the
density `V_j(t, τ)` of those dosed with vaccine `j` at time `t - τ` (`τ ∈ [0, T_j]`), dosed at
rate `p_j`, their model with `m` vaccines is

  `S' = -ρ_S I S + R(t, T_R) + ∑_j V_j(t, T_j) - ∑_j p_j`,
  `I' = (ρ_S S + ∫₀^{T_R} ρ_R(τ) R(t, τ) dτ + ∑_j ∫₀^{T_j} ρ_j(τ) V_j(t, τ) dτ) I - θ I - μ I`,
  `∂ₜ R + ∂_τ R = -ρ_R(τ) R I`,   `R(t, 0) = θ I`,
  `∂ₜ V_j + ∂_τ V_j = -ρ_j(τ) V_j I`,   `V_j(t, 0) = p_j`,

with infectivity `ρ_S`, recovery rate `θ`, disease mortality `μ` and residual susceptibilities
`ρ_R`, `ρ_j`; individuals return to `S` at the end of their immunity window. The source's typical
choice is `ρ_R(τ) = ρ_R⁻ + (ρ_S - ρ_R⁻) Φ(τ / T_R)` with `Φ(s) = (4 - 3 s) s³`.

## Conventions

* Each immune compartment is a McKendrick–von Foerster equation in `τ`, solved along
  characteristics in the sense of `McKendrickVonFoerster.IsSolution` on `[0, Tend] × [0, ∞)`.
  The equations for `S` and `I` hold with derivatives within `[0, Tend]`.
* The dosing rates `p j t` are functions of time; a feedback strategy enters through its values
  along the trajectory. The source's controls are nonnegative; no result here needs it.
* The results that differentiate under the integral sign or follow characteristics ask the
  densities to be continuously differentiable on `ℝ²` and the residual susceptibilities to be
  continuous; mass balance and the casualty formulas also ask the window ends `T_R`, `T_j` to be
  nonnegative.

## Main definitions

* `risingProfile`, `recoverySusceptibility`: `Φ` and the typical `ρ_R`.
* `Model`, `Trajectory`, `Model.IsSolution`: parameters, trajectories and solutions.
* `Model.weightedSusceptibles`, `Model.totalPopulation`, `Model.reproductionNumber`: the factor
  of `I` in the infected equation, the total population and the source's index `𝓡₀(t)`.

## Main results

* `monotoneOn_risingProfile`, `recoverySusceptibility_mem_Icc` and their companions: `Φ` rises
  continuously from `Φ(0) = 0` to `Φ(1) = 1`, and `ρ_R` rises from `ρ_R⁻` to `ρ_S` on `[0, T_R]`
  when `ρ_R⁻ ≤ ρ_S` and `T_R > 0`.
* `Model.IsSolution.hasDerivAt_totalPopulation`: mass balance, the total population has
  derivative `-μ I`; `Model.IsSolution.totalPopulation_sub_eq_integral`: the casualties between
  `t₀` and `t₁` are `∫_{t₀}^{t₁} μ I`.
* `Model.IsSolution.R_eq_of_lt`, `R_eq_of_le`, `V_eq_of_lt`, `V_eq_of_le`: the densities along
  characteristics, e.g. `V_j(t, τ) = p_j(t - τ) exp(-∫₀^τ ρ_j(s) I(t - τ + s) ds)` for
  `0 ≤ τ < t ≤ Tend`; `Model.IsSolution.hasDerivWithinAt_S_delay`: the delayed return fluxes
  into `S` at times after every window end.
* `Model.IsSolution.sir`: without vaccines, reinfection and return flux, `(S, I)` solves the
  classical SIR equations with removal rate `θ + μ`.
* `Model.IsSolution.one_lt_reproductionNumber_iff`, `reproductionNumber_lt_one_iff`: for
  `I(t) > 0` and `θ + μ > 0`, `𝓡₀(t) > 1` exactly when `I` grows and `𝓡₀(t) < 1` exactly when it
  decreases.
* `Model.IsSolution.I_eq_of_reproductionNumber_eq`,
  `totalPopulation_sub_of_reproductionNumber_eq`,
  `totalPopulation_sub_of_reproductionNumber_eq_one`: if `𝓡₀ = r` on `[t₀, t₁]`, then `I` is
  exponential there and the casualties are the source's closed forms.

Not formalized: existence of solutions, the age-structured systems of the source's Section 4,
the comparison of vaccination strategies as an optimal control problem, and the numerical
integrations.

## References

* R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple vaccines
  having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
  doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, Sections 2 and 3 and Appendix A.
  Locators follow the preprint.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace Domains.Biology.Epidemiology.TimeSinceImmunizationSIR

/-- **Rising profile `Φ`.** `Φ(s) = (4 - 3 s) s³`, which is continuous with `Φ(0) = 0` and
`Φ(1) = 1` and is monotone on `[0, 1]` (`monotoneOn_risingProfile`).

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, eq. (2.3). -/
def risingProfile (s : ℝ) : ℝ :=
  (4 - 3 * s) * s ^ 3

/-- **Residual susceptibility after recovery.** The typical choice
`ρ_R(τ) = ρ_R⁻ + (ρ_S - ρ_R⁻) Φ(τ / T_R)` of the source, with `ρmin = ρ_R⁻`, `ρS = ρ_S` and
`TR = T_R`.

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, eq. (2.3). -/
noncomputable def recoverySusceptibility (ρmin ρS TR τ : ℝ) : ℝ :=
  ρmin + (ρS - ρmin) * risingProfile (τ / TR)

/-- **Parameters of the time-since-immunization SIR model with `m` vaccines.** The constant
infectivity `ρ_S`, recovery rate `θ` and disease mortality `μ`, the end `T_R` of the immunity
window after recovery with the residual susceptibility `ρ_R(τ)` at time `τ` after recovery, and,
for each vaccine `j : Fin m`, the end `T_j` of its window with its residual susceptibility
`ρ_j(τ)`. No sign or size condition is imposed.

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, Section 3, eq. (3.4). -/
structure Model (m : ℕ) where
  /-- The infectivity `ρ_S` for susceptibles. -/
  ρS : ℝ
  /-- The recovery rate `θ`. -/
  θ : ℝ
  /-- The disease mortality `μ`. -/
  μ : ℝ
  /-- The end `T_R` of the immunity window after recovery. -/
  TR : ℝ
  /-- The residual susceptibility `ρ_R(τ)` at time `τ` after recovery. -/
  ρR : ℝ → ℝ
  /-- The end `T_j` of the immunity window of vaccine `j`. -/
  T : Fin m → ℝ
  /-- The residual susceptibility `ρ_j(τ)` at time `τ` after a dose of vaccine `j`. -/
  ρV : Fin m → ℝ → ℝ

/-- **Trajectory of the time-since-immunization SIR model with `m` vaccines.** Functions of time
`S` and `I`, and the densities `R(t, τ)` and `V_j(t, τ)` over the time `τ` since recovery or
since a dose of vaccine `j`. Only their values at the times and ages read by `Model.IsSolution`
enter the model.

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, Section 3, eq. (3.4). -/
structure Trajectory (m : ℕ) where
  /-- The susceptible population `S(t)`. -/
  S : ℝ → ℝ
  /-- The infected population `I(t)`. -/
  I : ℝ → ℝ
  /-- The density `R(t, τ)` of individuals who recovered at time `t - τ`. -/
  R : ℝ → ℝ → ℝ
  /-- The density `V_j(t, τ)` of individuals dosed with vaccine `j` at time `t - τ`. -/
  V : Fin m → ℝ → ℝ → ℝ

namespace Model

variable {m : ℕ} (M : Model m)

/-- **Susceptibility-weighted population.** The factor
`ρ_S S(t) + ∫₀^{T_R} ρ_R(τ) R(t, τ) dτ + ∑_j ∫₀^{T_j} ρ_j(τ) V_j(t, τ) dτ` of `I` in the infected
equation. Lean reads the integral of a function that is not interval integrable as `0`.

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, eq. (3.4). -/
noncomputable def weightedSusceptibles (X : Trajectory m) (t : ℝ) : ℝ :=
  M.ρS * X.S t + (∫ τ in 0..M.TR, M.ρR τ * X.R t τ) +
    ∑ j, ∫ τ in 0..M.T j, M.ρV j τ * X.V j t τ

/-- **Solution of the time-since-immunization SIR model with `m` vaccines.** For dosing rates
`p j t` (the controls, given as functions of time along the trajectory) and a time horizon
`Tend`:

* `S' = -ρ_S I S + R(t, T_R) + ∑_j V_j(t, T_j) - ∑_j p_j(t)` and
  `I' = (ρ_S S + ∫₀^{T_R} ρ_R R + ∑_j ∫₀^{T_j} ρ_j V_j) I - θ I - μ I` at every time
  `t ∈ [0, Tend]`, with one-sided derivatives at the endpoints (`HasDerivWithinAt` on
  `[0, Tend]`);
* `R` solves `∂ₜ R + ∂_τ R = -ρ_R(τ) R I` with `R(t, 0) = θ I(t)`, and each `V_j` solves
  `∂ₜ V_j + ∂_τ V_j = -ρ_j(τ) V_j I` with `V_j(t, 0) = p_j(t)`, along characteristics on
  `[0, Tend] × [0, ∞)` in the sense of `McKendrickVonFoerster.IsSolution`, with their own values
  at time `0` as initial profiles.

The transport identities are imposed at every age `τ ≥ 0`, also beyond the immunity windows,
where the equations for `S` and `I` do not read the densities.

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, Section 3, eq. (3.4). -/
structure IsSolution (p : Fin m → ℝ → ℝ) (Tend : ℝ) (X : Trajectory m) : Prop where
  /-- The susceptible equation. -/
  hasDerivWithinAt_S : ∀ t ∈ Icc 0 Tend, HasDerivWithinAt X.S
    (-(M.ρS * X.I t * X.S t) + X.R t M.TR + ∑ j, X.V j t (M.T j) - ∑ j, p j t) (Icc 0 Tend) t
  /-- The infected equation. -/
  hasDerivWithinAt_I : ∀ t ∈ Icc 0 Tend, HasDerivWithinAt X.I
    (M.weightedSusceptibles X t * X.I t - M.θ * X.I t - M.μ * X.I t) (Icc 0 Tend) t
  /-- The recovered transport equation. -/
  transport_R : McKendrickVonFoerster.IsSolution Tend (fun t τ => -(M.ρR τ * X.R t τ * X.I t))
    (X.R 0) (fun t => M.θ * X.I t) X.R
  /-- The vaccinated transport equations. -/
  transport_V : ∀ j, McKendrickVonFoerster.IsSolution Tend
    (fun t τ => -(M.ρV j τ * X.V j t τ * X.I t)) (X.V j 0) (p j) (X.V j)

/-- **Total population.** `S(t) + I(t) + ∫₀^{T_R} R(t, τ) dτ + ∑_j ∫₀^{T_j} V_j(t, τ) dτ`.

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, eq. (2.6) and Section 3. -/
noncomputable def totalPopulation (X : Trajectory m) (t : ℝ) : ℝ :=
  X.S t + X.I t + (∫ τ in 0..M.TR, X.R t τ) + ∑ j, ∫ τ in 0..M.T j, X.V j t τ

/-- **Reproduction index `𝓡₀(t)`.** The source's index
`𝓡₀(t) = (ρ_S S + ∫₀^{T_R} ρ_R R + ∑_j ∫₀^{T_j} ρ_j V_j) / (θ + μ)`, computed from the
trajectory at time `t` without `I(t)`. With Lean's `x / 0 = 0` it is `0` when `θ + μ = 0`.

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, eq. (3.5). -/
noncomputable def reproductionNumber (X : Trajectory m) (t : ℝ) : ℝ :=
  M.weightedSusceptibles X t / (M.θ + M.μ)

end Model

/-! ### The profile `Φ` and the recovery profile `ρ_R` -/

/-- **The rising profile vanishes at `0`.** `Φ(0) = 0`.

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, Figure 2.1 caption, after eq. (2.3). -/
theorem risingProfile_zero : risingProfile 0 = 0 := by
  norm_num [risingProfile]

/-- **The rising profile is `1` at `1`.** `Φ(1) = 1`.

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, Figure 2.1 caption, after eq. (2.3). -/
theorem risingProfile_one : risingProfile 1 = 1 := by
  norm_num [risingProfile]

/-- **The rising profile is continuous.**

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, Figure 2.1 caption, after eq. (2.3). -/
theorem continuous_risingProfile : Continuous risingProfile := by
  unfold risingProfile
  fun_prop

/-- **The rising profile is monotone on `[0, 1]`.**

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, Figure 2.1 caption, after eq. (2.3). -/
theorem monotoneOn_risingProfile : MonotoneOn risingProfile (Icc 0 1) := by
  intro x hx y hy hxy
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  have h1 : x ^ 3 ≤ x ^ 2 := by nlinarith [mul_nonneg (mul_nonneg hx0 hx0) (sub_nonneg.2 hx1)]
  have h2 : y ^ 3 ≤ y ^ 2 := by nlinarith [mul_nonneg (mul_nonneg hy0 hy0) (sub_nonneg.2 hy1)]
  have h3 : x * y ^ 2 ≤ x * y := by nlinarith [mul_nonneg (mul_nonneg hx0 hy0) (sub_nonneg.2 hy1)]
  have h4 : x ^ 2 * y ≤ x * y := by nlinarith [mul_nonneg (mul_nonneg hx0 hy0) (sub_nonneg.2 hx1)]
  have key : 0 ≤ 4 * (x ^ 2 + x * y + y ^ 2) - 3 * ((x + y) * (x ^ 2 + y ^ 2)) := by
    nlinarith [sq_nonneg (x - y)]
  have : risingProfile y - risingProfile x =
      (y - x) * (4 * (x ^ 2 + x * y + y ^ 2) - 3 * ((x + y) * (x ^ 2 + y ^ 2))) := by
    unfold risingProfile; ring
  nlinarith [mul_nonneg (sub_nonneg.2 hxy) key]

/-- **Residual susceptibility right after recovery.** `ρ_R(0) = ρ_R⁻`.

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, eq. (2.3) and the text after Figure 2.1.
-/
theorem recoverySusceptibility_zero (ρmin ρS TR : ℝ) :
    recoverySusceptibility ρmin ρS TR 0 = ρmin := by
  simp [recoverySusceptibility, risingProfile_zero]

/-- **Residual susceptibility at the end of the window.** `ρ_R(T_R) = ρ_S` for `T_R ≠ 0`.

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, eq. (2.3) and the text after Figure 2.1.
-/
theorem recoverySusceptibility_self (ρmin ρS : ℝ) {TR : ℝ} (hTR : TR ≠ 0) :
    recoverySusceptibility ρmin ρS TR TR = ρS := by
  simp [recoverySusceptibility, div_self hTR, risingProfile_one]

/-- **The residual susceptibility after recovery is continuous in `τ`.**

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, eq. (2.3). -/
theorem continuous_recoverySusceptibility (ρmin ρS TR : ℝ) :
    Continuous (recoverySusceptibility ρmin ρS TR) := by
  unfold recoverySusceptibility
  exact continuous_const.add (continuous_const.mul
    (continuous_risingProfile.comp (continuous_id.div_const TR)))

/-- **The residual susceptibility after recovery rises on `[0, T_R]`.** For `ρ_R⁻ ≤ ρ_S` and
`T_R > 0`, `ρ_R` is monotone on `[0, T_R]`.

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, eq. (2.3) and the text after Figure 2.1.
-/
theorem monotoneOn_recoverySusceptibility {ρmin ρS TR : ℝ} (h : ρmin ≤ ρS) (hTR : 0 < TR) :
    MonotoneOn (recoverySusceptibility ρmin ρS TR) (Icc 0 TR) := by
  intro x hx y hy hxy
  have hmem : ∀ z ∈ Icc 0 TR, z / TR ∈ Icc (0 : ℝ) 1 := fun z hz =>
    ⟨div_nonneg hz.1 hTR.le, (div_le_one hTR).2 hz.2⟩
  have := monotoneOn_risingProfile (hmem x hx) (hmem y hy)
    (div_le_div_of_nonneg_right hxy hTR.le)
  unfold recoverySusceptibility
  nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 h)]

/-- **The residual susceptibility after recovery stays between `ρ_R⁻` and `ρ_S`.** For
`ρ_R⁻ ≤ ρ_S`, `T_R > 0` and `τ ∈ [0, T_R]`, `ρ_R⁻ ≤ ρ_R(τ) ≤ ρ_S`.

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, eq. (2.3) and the text after Figure 2.1.
-/
theorem recoverySusceptibility_mem_Icc {ρmin ρS TR τ : ℝ} (h : ρmin ≤ ρS) (hTR : 0 < TR)
    (hτ : τ ∈ Icc 0 TR) : recoverySusceptibility ρmin ρS TR τ ∈ Icc ρmin ρS := by
  have h0 := monotoneOn_recoverySusceptibility h hTR ⟨le_rfl, hTR.le⟩ hτ hτ.1
  have h1 := monotoneOn_recoverySusceptibility h hTR hτ ⟨hTR.le, le_rfl⟩ hτ.2
  rw [recoverySusceptibility_zero] at h0
  rw [recoverySusceptibility_self _ _ hTR.ne'] at h1
  exact ⟨h0, h1⟩

/-! ### Transport of a `C¹` density -/

section Transport

variable {u : ℝ → ℝ → ℝ}

private theorem hasFDerivAt_uncurry (hC : ContDiff ℝ 1 (Function.uncurry u)) (p : ℝ × ℝ) :
    HasFDerivAt (Function.uncurry u) (fderiv ℝ (Function.uncurry u) p) p :=
  (hC.differentiable one_ne_zero p).hasFDerivAt

private theorem continuous_fderiv_apply (hC : ContDiff ℝ 1 (Function.uncurry u)) (v : ℝ × ℝ) :
    Continuous fun p => fderiv ℝ (Function.uncurry u) p v :=
  (hC.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem hasDerivAt_time (hC : ContDiff ℝ 1 (Function.uncurry u)) (t a : ℝ) :
    HasDerivAt (fun s => u s a) (fderiv ℝ (Function.uncurry u) (t, a) (1, 0)) t := by
  have h := (hasFDerivAt_uncurry hC (t, a)).comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t a))
  exact h

private theorem hasDerivAt_age (hC : ContDiff ℝ 1 (Function.uncurry u)) (t a : ℝ) :
    HasDerivAt (fun s => u t s) (fderiv ℝ (Function.uncurry u) (t, a) (0, 1)) a := by
  have h := (hasFDerivAt_uncurry hC (t, a)).comp_hasDerivAt a
    ((hasDerivAt_const a t).prodMk (hasDerivAt_id a))
  exact h

private theorem continuous_slice (hC : ContDiff ℝ 1 (Function.uncurry u)) (t : ℝ) :
    Continuous (u t) :=
  hC.continuous.comp (continuous_const.prodMk continuous_id)

-- Differentiation under the integral sign for a `C¹` density.
private theorem hasDerivAt_integral_slice (hC : ContDiff ℝ 1 (Function.uncurry u)) (t a b : ℝ) :
    HasDerivAt (fun s => ∫ τ in a..b, u s τ)
      (∫ τ in a..b, fderiv ℝ (Function.uncurry u) (t, τ) (1, 0)) t := by
  have hd := continuous_fderiv_apply hC (1, 0)
  have hK : IsCompact (Metric.closedBall t 1 ×ˢ uIcc a b) :=
    (isCompact_closedBall t 1).prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := u) (F' := fun s τ => fderiv ℝ (Function.uncurry u) (s, τ) (1, 0))
    (bound := fun _ => M) (s := Metric.ball t 1)
    (Metric.ball_mem_nhds t one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun s => (continuous_slice hC s).aestronglyMeasurable
  · exact (continuous_slice hC t).intervalIntegrable _ _
  · exact (hd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun τ hτ s hs =>
      hM (s, τ) ⟨Metric.ball_subset_closedBall hs, uIoc_subset_uIcc hτ⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun τ _ s _ => hasDerivAt_time hC s τ

variable {Tend : ℝ} {k : ℝ → ℝ} {I u₀ b : ℝ → ℝ}

-- Along a characteristic, a `C¹` solution has derivative `f(t, a)`.
private theorem charDeriv_eq
    (hu : McKendrickVonFoerster.IsSolution Tend (fun t a => -(k a * u t a * I t)) u₀ b u)
    (hC : ContDiff ℝ 1 (Function.uncurry u)) (hk : Continuous k)
    (hI : ContinuousOn I (Ioo 0 Tend)) {t a : ℝ} (ht : t ∈ Ioo 0 Tend) (ha : 0 < a) :
    fderiv ℝ (Function.uncurry u) (t, a) (1, 1) = -(k a * u t a * I t) := by
  set g : ℝ → ℝ := fun s => -(k (a - t + s) * u s (a - t + s) * I s) with hg
  have hm : 0 < min t a := lt_min ht.1 ha
  have hgc : ContinuousOn g (Ioo 0 Tend) := by
    have h1 : Continuous fun s => k (a - t + s) * u s (a - t + s) :=
      (hk.comp (continuous_const.add continuous_id)).mul
        (hC.continuous.comp (continuous_id.prodMk (continuous_const.add continuous_id)))
    exact (h1.continuousOn.mul hI).neg
  have hint : IntervalIntegrable g volume (t - min t a) t :=
    hu.integrable t a ht.1.le ht.2.le ha.le
  have hFTC : HasDerivAt (fun x => ∫ s in (t - min t a)..x, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right hint
      (hgc.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hgc.continuousAt (isOpen_Ioo.mem_nhds ht))
  have hsub : HasDerivAt (fun h : ℝ => t - h) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub t
  have hψ : HasDerivAt (fun h => u t a - (∫ s in (t - min t a)..t, g s) +
      ∫ s in (t - min t a)..(t - h), g s) (g t * -1) 0 := by
    have h := (hFTC.comp_of_eq (0 : ℝ) hsub (by simp)).const_add
      (u t a - ∫ s in (t - min t a)..t, g s)
    exact h
  have hφ : HasDerivAt (fun h => u (t - h) (a - h))
      (fderiv ℝ (Function.uncurry u) (t, a) (-1, -1)) 0 := by
    have hsub' : HasDerivAt (fun h : ℝ => a - h) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub a
    have h := (hasFDerivAt_uncurry hC (t, a)).comp_hasDerivAt_of_eq (0 : ℝ)
      (hsub.prodMk hsub') (by simp)
    exact h
  have heq : (fun h => u (t - h) (a - h)) =ᶠ[𝓝[Ici 0] 0] fun h => u t a -
      (∫ s in (t - min t a)..t, g s) + ∫ s in (t - min t a)..(t - h), g s := by
    filter_upwards [Icc_mem_nhdsGE hm] with h hh
    have hc := hu.characteristic t a h ht.1.le ht.2.le ha.le hh.1 hh.2
    have hsplit := intervalIntegral.integral_interval_sub_left hint
      (hint.mono_set (by
        rw [uIcc_of_le (by linarith [hh.2, min_le_left t a] : t - min t a ≤ t - h),
          uIcc_of_le (by linarith [hm] : t - min t a ≤ t)]
        exact Icc_subset_Icc le_rfl (by linarith [hh.1])))
    simp only [McKendrickVonFoerster.charIntegral] at hc
    change u t a = u (t - h) (a - h) + ∫ s in (t - h)..t, g s at hc
    linarith
  have h1 := hψ.hasDerivWithinAt.congr_of_eventuallyEq heq (by simp only [sub_zero]; ring)
  have h2 := hφ.hasDerivWithinAt (s := Ici 0)
  have := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h2 h1
  have hneg : fderiv ℝ (Function.uncurry u) (t, a) (-1, -1) =
      -fderiv ℝ (Function.uncurry u) (t, a) (1, 1) := by
    rw [← map_neg]; simp
  rw [hneg] at this
  simp only [hg, sub_add_cancel] at this
  linarith

-- The balance of a `C¹` solution over the ages `[0, T]`.
private theorem hasDerivAt_integral_of_isSolution
    (hu : McKendrickVonFoerster.IsSolution Tend (fun t a => -(k a * u t a * I t)) u₀ b u)
    (hC : ContDiff ℝ 1 (Function.uncurry u)) (hk : Continuous k)
    (hI : ContinuousOn I (Ioo 0 Tend)) {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Ioo 0 Tend) :
    HasDerivAt (fun s => ∫ τ in 0..T, u s τ)
      (b t - u t T - (∫ τ in 0..T, k τ * u t τ) * I t) t := by
  convert hasDerivAt_integral_slice hC t 0 T using 1
  set D := fderiv ℝ (Function.uncurry u)
  have hsplit : ∀ τ, D (t, τ) (1, 0) = D (t, τ) (1, 1) - D (t, τ) (0, 1) := by
    intro τ; rw [← map_sub]; simp
  have hc1 : Continuous fun τ => D (t, τ) (1, 1) :=
    (continuous_fderiv_apply hC (1, 1)).comp (continuous_const.prodMk continuous_id)
  have hc2 : Continuous fun τ => D (t, τ) (0, 1) :=
    (continuous_fderiv_apply hC (0, 1)).comp (continuous_const.prodMk continuous_id)
  have hftc : ∫ τ in 0..T, D (t, τ) (0, 1) = u t T - u t 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_age hC t x)
      (hc2.intervalIntegrable _ _)
  have hchar : ∫ τ in 0..T, D (t, τ) (1, 1) = ∫ τ in 0..T, -(k τ * u t τ * I t) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ => ?_)
    rw [uIoc_of_le hT] at hτ
    exact charDeriv_eq hu hC hk hI ht hτ.1
  rw [intervalIntegral.integral_congr (g := fun τ => D (t, τ) (1, 1) - D (t, τ) (0, 1))
    (fun τ _ => hsplit τ), intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _), hftc, hchar, hu.boundary t ht.1 ht.2.le,
    intervalIntegral.integral_neg, intervalIntegral.integral_mul_const]
  ring

-- Along a characteristic segment inside `[0, Tend] × [0, ∞)`, a `C¹` solution decays at the
-- integrated rate.
private theorem charSegment
    (hu : McKendrickVonFoerster.IsSolution Tend (fun t a => -(k a * u t a * I t)) u₀ b u)
    (hC : ContDiff ℝ 1 (Function.uncurry u)) (hk : Continuous k)
    (hI : ContinuousOn I (Icc 0 Tend)) {t₀ a₀ L : ℝ} (ht₀ : 0 ≤ t₀) (ha₀ : 0 ≤ a₀) (hL : 0 ≤ L)
    (hT : t₀ + L ≤ Tend) :
    u (t₀ + L) (a₀ + L) = u t₀ a₀ * exp (-∫ s in 0..L, k (a₀ + s) * I (t₀ + s)) := by
  rcases hL.eq_or_lt with rfl | hL
  · simp
  set q : ℝ → ℝ := fun s => k (a₀ + s) * I (t₀ + s) with hq
  have hqc : ContinuousOn q (Icc 0 L) := by
    refine (hk.comp (continuous_const.add continuous_id)).continuousOn.mul ?_
    exact hI.comp (continuous_const.add continuous_id).continuousOn
      (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  set K : ℝ → ℝ := fun s => ∫ σ in 0..s, q σ with hK
  set z : ℝ → ℝ := fun s => u (t₀ + s) (a₀ + s) * exp (K s) with hz
  have hKc : ContinuousOn K (Icc 0 L) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := L)
      (f := q) (by rw [uIcc_of_le hL.le]; exact hqc.integrableOn_Icc)
    rwa [uIcc_of_le hL.le] at this
  have hzc : ContinuousOn z (Icc 0 L) :=
    ((hC.continuous.comp ((continuous_const.add continuous_id).prodMk
      (continuous_const.add continuous_id))).continuousOn).mul (hKc.rexp)
  have hzd : ∀ s ∈ Ioo 0 L, HasDerivAt z 0 s := by
    intro s hs
    have hts : t₀ + s ∈ Ioo 0 Tend := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hy : HasDerivAt (fun s => u (t₀ + s) (a₀ + s))
        (fderiv ℝ (Function.uncurry u) (t₀ + s, a₀ + s) (1, 1)) s := by
      have h := (hasFDerivAt_uncurry hC (t₀ + s, a₀ + s)).comp_hasDerivAt s
        (((hasDerivAt_id s).const_add t₀).prodMk ((hasDerivAt_id s).const_add a₀))
      exact h
    rw [charDeriv_eq hu hC hk (hI.mono Ioo_subset_Icc_self) hts (by linarith [hs.1])] at hy
    have hqo : ContinuousOn q (Ioo 0 L) := hqc.mono Ioo_subset_Icc_self
    have hKd : HasDerivAt K (q s) s :=
      intervalIntegral.integral_hasDerivAt_right
        ((hqc.mono (by rw [uIcc_of_le hs.1.le]; exact Icc_subset_Icc le_rfl hs.2.le)
          ).intervalIntegrable)
        (hqo.stronglyMeasurableAtFilter isOpen_Ioo s hs)
        (hqo.continuousAt (isOpen_Ioo.mem_nhds hs))
    convert hy.mul hKd.exp using 1
    simp only [hq]
    ring
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope z (fun _ => 0) hL hzc hzd
  have hzL : z L = z 0 := by
    have hne : L - 0 ≠ 0 := by linarith
    field_simp at hc
    linarith
  simp only [hz, hK, add_zero, intervalIntegral.integral_same, exp_zero, mul_one] at hzL
  calc u (t₀ + L) (a₀ + L) = u (t₀ + L) (a₀ + L) * exp (K L) * exp (-K L) := by
        rw [mul_assoc, ← exp_add]; simp
    _ = _ := by rw [hzL]

end Transport

namespace Model

variable {m : ℕ} {M : Model m} {p : Fin m → ℝ → ℝ} {Tend : ℝ} {X : Trajectory m}

namespace IsSolution

/-- **The infected population of a solution is continuous on `[0, Tend]`.**

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, eq. (3.4). -/
theorem continuousOn_I (hX : M.IsSolution p Tend X) : ContinuousOn X.I (Icc 0 Tend) :=
  fun t ht => (hX.hasDerivWithinAt_I t ht).continuousWithinAt

/-- **The susceptible population of a solution is continuous on `[0, Tend]`.**

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, eq. (3.4). -/
theorem continuousOn_S (hX : M.IsSolution p Tend X) : ContinuousOn X.S (Icc 0 Tend) :=
  fun t ht => (hX.hasDerivWithinAt_S t ht).continuousWithinAt

/-- **Mass balance.** Along a solution whose densities `R` and `V_j` are continuously
differentiable on `ℝ²`, with continuous residual susceptibilities and nonnegative window ends,
the total population changes only through disease deaths: its derivative at every time
`t ∈ (0, Tend)` is `-μ I(t)`.

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, Section 2, the displayed identity after
eq. (2.2), eq. (2.6) and eq. (4.4). -/
theorem hasDerivAt_totalPopulation (hX : M.IsSolution p Tend X)
    (hR : ContDiff ℝ 1 (Function.uncurry X.R)) (hV : ∀ j, ContDiff ℝ 1 (Function.uncurry (X.V j)))
    (hρR : Continuous M.ρR) (hρV : ∀ j, Continuous (M.ρV j)) (hTR : 0 ≤ M.TR)
    (hT : ∀ j, 0 ≤ M.T j) {t : ℝ} (ht : t ∈ Ioo 0 Tend) :
    HasDerivAt (M.totalPopulation X) (-(M.μ * X.I t)) t := by
  have hI := hX.continuousOn_I.mono (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := Tend))
  have hnhds : Icc 0 Tend ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hS := (hX.hasDerivWithinAt_S t (Ioo_subset_Icc_self ht)).hasDerivAt hnhds
  have hI' := (hX.hasDerivWithinAt_I t (Ioo_subset_Icc_self ht)).hasDerivAt hnhds
  have hRi := hasDerivAt_integral_of_isSolution hX.transport_R hR hρR hI hTR ht
  have hVi : HasDerivAt (fun s => ∑ j, ∫ τ in 0..M.T j, X.V j s τ)
      (∑ j, (p j t - X.V j t (M.T j) - (∫ τ in 0..M.T j, M.ρV j τ * X.V j t τ) * X.I t)) t :=
    HasDerivAt.fun_sum fun j _ =>
      hasDerivAt_integral_of_isSolution (hX.transport_V j) (hV j) (hρV j) hI (hT j) ht
  refine (((hS.fun_add hI').fun_add hRi).fun_add hVi).congr_deriv ?_
  simp only [weightedSusceptibles, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- **Casualties.** Under the hypotheses of `hasDerivAt_totalPopulation`, for
`0 ≤ t₀ ≤ t₁ ≤ Tend` the decrease of the total population from `t₀` to `t₁` equals
`∫_{t₀}^{t₁} μ I(t) dt`.

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, eq. (2.6). -/
theorem totalPopulation_sub_eq_integral (hX : M.IsSolution p Tend X)
    (hR : ContDiff ℝ 1 (Function.uncurry X.R)) (hV : ∀ j, ContDiff ℝ 1 (Function.uncurry (X.V j)))
    (hρR : Continuous M.ρR) (hρV : ∀ j, Continuous (M.ρV j)) (hTR : 0 ≤ M.TR)
    (hT : ∀ j, 0 ≤ M.T j) {t₀ t₁ : ℝ} (h₀ : 0 ≤ t₀) (h₀₁ : t₀ ≤ t₁) (h₁ : t₁ ≤ Tend) :
    M.totalPopulation X t₀ - M.totalPopulation X t₁ = ∫ t in t₀..t₁, M.μ * X.I t := by
  have hsub : Icc t₀ t₁ ⊆ Icc 0 Tend := Icc_subset_Icc h₀ h₁
  have hIc : ContinuousOn X.I (Icc t₀ t₁) := hX.continuousOn_I.mono hsub
  have hcont : ContinuousOn (M.totalPopulation X) (Icc t₀ t₁) := by
    have hRc : Continuous fun s => ∫ τ in 0..M.TR, X.R s τ :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hR.continuous _ _
    have hVc : Continuous fun s => ∑ j, ∫ τ in 0..M.T j, X.V j s τ :=
      continuous_finsetSum _ fun j _ =>
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hV j).continuous _ _
    exact (((hX.continuousOn_S.mono hsub).add hIc).add hRc.continuousOn).add hVc.continuousOn
  have hderiv : ∀ x ∈ Ioo t₀ t₁, HasDerivAt (M.totalPopulation X) (-(M.μ * X.I x)) x :=
    fun x hx => hX.hasDerivAt_totalPopulation hR hV hρR hρV hTR hT
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hint : IntervalIntegrable (fun x => -(M.μ * X.I x)) volume t₀ t₁ :=
    ((continuousOn_const.mul hIc).neg).intervalIntegrable_of_Icc h₀₁
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h₀₁ hcont hderiv hint
  rw [intervalIntegral.integral_neg] at this
  linarith

/-- **Recovered density along characteristics from the boundary.** For a solution whose `R` is
continuously differentiable on `ℝ²` and a continuous `ρ_R`, and `0 ≤ τ < t ≤ Tend`,
`R(t, τ) = θ I(t - τ) exp(-∫₀^τ ρ_R(s) I(t - τ + s) ds)`.

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, Lemma A.1. -/
theorem R_eq_of_lt (hX : M.IsSolution p Tend X) (hR : ContDiff ℝ 1 (Function.uncurry X.R))
    (hρR : Continuous M.ρR) {t τ : ℝ} (hτ : 0 ≤ τ) (hτt : τ < t) (ht : t ≤ Tend) :
    X.R t τ = M.θ * X.I (t - τ) * exp (-∫ s in 0..τ, M.ρR s * X.I (t - τ + s)) := by
  have h := charSegment hX.transport_R hR hρR hX.continuousOn_I (t₀ := t - τ) (a₀ := 0) (L := τ)
    (by linarith) le_rfl hτ (by linarith)
  simp only [sub_add_cancel, zero_add] at h
  rw [h, hX.transport_R.boundary (t - τ) (by linarith) (by linarith)]

/-- **Recovered density along characteristics from the initial profile.** For a solution whose
`R` is continuously differentiable on `ℝ²` and a continuous `ρ_R`, and `0 ≤ t ≤ τ` with
`t ≤ Tend`, `R(t, τ) = R(0, τ - t) exp(-∫₀^t ρ_R(τ - t + s) I(s) ds)`.

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, Lemma A.1. -/
theorem R_eq_of_le (hX : M.IsSolution p Tend X) (hR : ContDiff ℝ 1 (Function.uncurry X.R))
    (hρR : Continuous M.ρR) {t τ : ℝ} (ht : 0 ≤ t) (htτ : t ≤ τ) (htT : t ≤ Tend) :
    X.R t τ = X.R 0 (τ - t) * exp (-∫ s in 0..t, M.ρR (τ - t + s) * X.I s) := by
  have h := charSegment hX.transport_R hR hρR hX.continuousOn_I (t₀ := 0) (a₀ := τ - t) (L := t)
    le_rfl (by linarith) ht (by linarith)
  simp only [sub_add_cancel, zero_add] at h
  exact h

/-- **Vaccinated density along characteristics from the doses.** For a solution whose `V_j` is
continuously differentiable on `ℝ²` and a continuous `ρ_j`, and `0 ≤ τ < t ≤ Tend`,
`V_j(t, τ) = p_j(t - τ) exp(-∫₀^τ ρ_j(s) I(t - τ + s) ds)`.

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, Lemma A.1. -/
theorem V_eq_of_lt (hX : M.IsSolution p Tend X) (j : Fin m)
    (hV : ContDiff ℝ 1 (Function.uncurry (X.V j))) (hρV : Continuous (M.ρV j)) {t τ : ℝ}
    (hτ : 0 ≤ τ) (hτt : τ < t) (ht : t ≤ Tend) :
    X.V j t τ = p j (t - τ) * exp (-∫ s in 0..τ, M.ρV j s * X.I (t - τ + s)) := by
  have h := charSegment (hX.transport_V j) hV hρV hX.continuousOn_I (t₀ := t - τ) (a₀ := 0)
    (L := τ) (by linarith) le_rfl hτ (by linarith)
  simp only [sub_add_cancel, zero_add] at h
  rw [h, (hX.transport_V j).boundary (t - τ) (by linarith) (by linarith)]

/-- **Vaccinated density along characteristics from the initial profile.** For a solution whose
`V_j` is continuously differentiable on `ℝ²` and a continuous `ρ_j`, and `0 ≤ t ≤ τ` with
`t ≤ Tend`, `V_j(t, τ) = V_j(0, τ - t) exp(-∫₀^t ρ_j(τ - t + s) I(s) ds)`.

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, Lemma A.1. -/
theorem V_eq_of_le (hX : M.IsSolution p Tend X) (j : Fin m)
    (hV : ContDiff ℝ 1 (Function.uncurry (X.V j))) (hρV : Continuous (M.ρV j)) {t τ : ℝ}
    (ht : 0 ≤ t) (htτ : t ≤ τ) (htT : t ≤ Tend) :
    X.V j t τ = X.V j 0 (τ - t) * exp (-∫ s in 0..t, M.ρV j (τ - t + s) * X.I s) := by
  have h := charSegment (hX.transport_V j) hV hρV hX.continuousOn_I (t₀ := 0) (a₀ := τ - t)
    (L := t) le_rfl (by linarith) ht (by linarith)
  simp only [sub_add_cancel, zero_add] at h
  exact h

/-- **Delayed return fluxes.** For a solution with continuously differentiable densities and
continuous residual susceptibilities, at a time `t ∈ [0, Tend]` after every window end
(`0 ≤ T_R < t` and `0 ≤ T_j < t`), the susceptible equation reads
`S' = -ρ_S I S + θ I(t - T_R) e^{-∫₀^{T_R} ρ_R(s) I(t - T_R + s) ds}`
`+ ∑_j p_j(t - T_j) e^{-∫₀^{T_j} ρ_j(s) I(t - T_j + s) ds} - ∑_j p_j(t)`.

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, eq. (3.4) and Lemma A.1. -/
theorem hasDerivWithinAt_S_delay (hX : M.IsSolution p Tend X)
    (hR : ContDiff ℝ 1 (Function.uncurry X.R)) (hV : ∀ j, ContDiff ℝ 1 (Function.uncurry (X.V j)))
    (hρR : Continuous M.ρR) (hρV : ∀ j, Continuous (M.ρV j)) {t : ℝ} (ht : t ∈ Icc 0 Tend)
    (hTR : 0 ≤ M.TR ∧ M.TR < t) (hT : ∀ j, 0 ≤ M.T j ∧ M.T j < t) :
    HasDerivWithinAt X.S (-(M.ρS * X.I t * X.S t) +
      M.θ * X.I (t - M.TR) * exp (-∫ s in 0..M.TR, M.ρR s * X.I (t - M.TR + s)) +
      ∑ j, p j (t - M.T j) * exp (-∫ s in 0..M.T j, M.ρV j s * X.I (t - M.T j + s)) -
      ∑ j, p j t) (Icc 0 Tend) t := by
  have h := hX.hasDerivWithinAt_S t ht
  rw [hX.R_eq_of_lt hR hρR hTR.1 hTR.2 ht.2,
    Finset.sum_congr rfl fun j _ => hX.V_eq_of_lt j (hV j) (hρV j) (hT j).1 (hT j).2 ht.2] at h
  exact h

/-- **The infected equation through `𝓡₀`.** For `θ + μ ≠ 0`, at every `t ∈ [0, Tend]`,
`I' = (θ + μ) (𝓡₀(t) - 1) I(t)`.

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, eq. (2.8) and eq. (3.5). -/
theorem hasDerivWithinAt_I_eq_reproductionNumber (hX : M.IsSolution p Tend X)
    (hθμ : M.θ + M.μ ≠ 0) {t : ℝ} (ht : t ∈ Icc 0 Tend) :
    HasDerivWithinAt X.I ((M.θ + M.μ) * (M.reproductionNumber X t - 1) * X.I t)
      (Icc 0 Tend) t := by
  convert hX.hasDerivWithinAt_I t ht using 1
  unfold reproductionNumber
  field_simp
  ring

/-- **`𝓡₀(t) > 1` exactly when the infected population grows.** For `Tend > 0`,
`θ + μ > 0`, `t ∈ [0, Tend]` and `I(t) > 0`, `𝓡₀(t) > 1` if and only if the derivative of `I`
within `[0, Tend]` at `t` is positive.

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, the equivalences after eq. (2.8), and eq.
(3.5). -/
theorem one_lt_reproductionNumber_iff (hX : M.IsSolution p Tend X) (hT : 0 < Tend)
    (hθμ : 0 < M.θ + M.μ) {t : ℝ} (ht : t ∈ Icc 0 Tend) (hI : 0 < X.I t) :
    1 < M.reproductionNumber X t ↔ 0 < derivWithin X.I (Icc 0 Tend) t := by
  rw [(hX.hasDerivWithinAt_I_eq_reproductionNumber hθμ.ne' ht).derivWithin
    (uniqueDiffOn_Icc hT t ht)]
  constructor
  · intro h
    exact mul_pos (mul_pos hθμ (sub_pos.2 h)) hI
  · intro h
    by_contra hc
    have : (M.θ + M.μ) * (M.reproductionNumber X t - 1) * X.I t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hθμ.le (by linarith [not_lt.1 hc])) hI.le
    linarith

/-- **`𝓡₀(t) < 1` exactly when the infected population decreases.** For `Tend > 0`,
`θ + μ > 0`, `t ∈ [0, Tend]` and `I(t) > 0`, `𝓡₀(t) < 1` if and only if the derivative of `I`
within `[0, Tend]` at `t` is negative.

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, the equivalences after eq. (2.8), and eq.
(3.5). -/
theorem reproductionNumber_lt_one_iff (hX : M.IsSolution p Tend X) (hT : 0 < Tend)
    (hθμ : 0 < M.θ + M.μ) {t : ℝ} (ht : t ∈ Icc 0 Tend) (hI : 0 < X.I t) :
    M.reproductionNumber X t < 1 ↔ derivWithin X.I (Icc 0 Tend) t < 0 := by
  rw [(hX.hasDerivWithinAt_I_eq_reproductionNumber hθμ.ne' ht).derivWithin
    (uniqueDiffOn_Icc hT t ht)]
  constructor
  · intro h
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hθμ (sub_neg.2 h)) hI
  · intro h
    by_contra hc
    have : 0 ≤ (M.θ + M.μ) * (M.reproductionNumber X t - 1) * X.I t :=
      mul_nonneg (mul_nonneg hθμ.le (by linarith [not_lt.1 hc])) hI.le
    linarith

/-- **Infected population under a stabilized `𝓡₀`.** For `θ + μ ≠ 0`, if `𝓡₀(s) = r` for
every `s ∈ [t₀, t₁]` with `0 ≤ t₀` and `t₁ ≤ Tend`, then
`I(t) = I(t₀) exp((r - 1) (θ + μ) (t - t₀))` for `t ∈ [t₀, t₁]`.

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, eq. (2.13), first line, and Lemma A.2. -/
theorem I_eq_of_reproductionNumber_eq (hX : M.IsSolution p Tend X) (hθμ : M.θ + M.μ ≠ 0)
    {t₀ t₁ r : ℝ} (h₀ : 0 ≤ t₀) (h₁ : t₁ ≤ Tend)
    (hr : ∀ s ∈ Icc t₀ t₁, M.reproductionNumber X s = r) :
    ∀ t ∈ Icc t₀ t₁, X.I t = X.I t₀ * exp ((r - 1) * (M.θ + M.μ) * (t - t₀)) := by
  intro t ht
  set c := (r - 1) * (M.θ + M.μ) with hc
  set z : ℝ → ℝ := fun s => X.I s * exp (-(c * (s - t₀))) with hz
  have hsub : Icc t₀ t₁ ⊆ Icc 0 Tend := Icc_subset_Icc h₀ h₁
  have hzc : ContinuousOn z (Icc t₀ t₁) :=
    (hX.continuousOn_I.mono hsub).mul (by fun_prop)
  have hzd : ∀ x ∈ Ico t₀ t₁, HasDerivWithinAt z 0 (Ici x) x := by
    intro x hx
    have hxI : x ∈ Icc 0 Tend := hsub (Ico_subset_Icc_self hx)
    have hI := hX.hasDerivWithinAt_I_eq_reproductionNumber hθμ hxI
    rw [hr x (Ico_subset_Icc_self hx)] at hI
    have he : HasDerivWithinAt (fun s => exp (-(c * (s - t₀)))) (exp (-(c * (x - t₀))) * -c)
        (Icc 0 Tend) x := by
      have : HasDerivAt (fun s => -(c * (s - t₀))) (-c) x := by
        simpa using (((hasDerivAt_id x).sub_const t₀).const_mul c).fun_neg
      exact this.exp.hasDerivWithinAt
    have hmem : Icc 0 Tend ∈ 𝓝[Ici x] x :=
      mem_of_superset (Icc_mem_nhdsGE (by linarith [hx.2] : x < Tend))
        (Icc_subset_Icc hxI.1 le_rfl)
    refine ((hI.fun_mul he).mono_of_mem_nhdsWithin hmem).congr_deriv ?_
    ring
  have := constant_of_has_deriv_right_zero hzc hzd t ht
  simp only [hz, sub_self, mul_zero, neg_zero, exp_zero, mul_one] at this
  calc X.I t = X.I t * exp (-(c * (t - t₀))) * exp (c * (t - t₀)) := by
        rw [mul_assoc, ← exp_add]; simp
    _ = _ := by rw [this]

/-- **Casualties under a stabilized `𝓡₀ ≠ 1`.** Under the hypotheses of
`hasDerivAt_totalPopulation` and `I_eq_of_reproductionNumber_eq`, with `t₀ ≤ t₁` and `r ≠ 1`,
the decrease of the total population from `t₀` to `t₁` is
`1 / (1 - r) · μ / (θ + μ) · (1 - exp(-(1 - r) (θ + μ) (t₁ - t₀))) · I(t₀)`.

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, eq. (2.14). -/
theorem totalPopulation_sub_of_reproductionNumber_eq (hX : M.IsSolution p Tend X)
    (hR : ContDiff ℝ 1 (Function.uncurry X.R)) (hV : ∀ j, ContDiff ℝ 1 (Function.uncurry (X.V j)))
    (hρR : Continuous M.ρR) (hρV : ∀ j, Continuous (M.ρV j)) (hTR : 0 ≤ M.TR)
    (hT : ∀ j, 0 ≤ M.T j) (hθμ : M.θ + M.μ ≠ 0) {t₀ t₁ r : ℝ} (h₀ : 0 ≤ t₀) (h₀₁ : t₀ ≤ t₁)
    (h₁ : t₁ ≤ Tend) (hr : ∀ s ∈ Icc t₀ t₁, M.reproductionNumber X s = r) (hr1 : r ≠ 1) :
    M.totalPopulation X t₀ - M.totalPopulation X t₁ =
      1 / (1 - r) * (M.μ / (M.θ + M.μ)) * (1 - exp (-((1 - r) * (M.θ + M.μ) * (t₁ - t₀)))) *
        X.I t₀ := by
  rw [hX.totalPopulation_sub_eq_integral hR hV hρR hρV hTR hT h₀ h₀₁ h₁]
  set c := (r - 1) * (M.θ + M.μ) with hc
  have hc0 : c ≠ 0 := mul_ne_zero (sub_ne_zero.2 hr1) hθμ
  have hI := hX.I_eq_of_reproductionNumber_eq hθμ h₀ h₁ hr
  rw [intervalIntegral.integral_congr (g := fun t => M.μ * X.I t₀ * exp (c * (t - t₀)))
    (fun t htt => by
      rw [uIcc_of_le h₀₁] at htt
      simp only [hI t htt]; ring)]
  have hF : ∀ x ∈ uIcc t₀ t₁, HasDerivAt (fun t => M.μ * X.I t₀ * (exp (c * (t - t₀)) / c))
      (M.μ * X.I t₀ * exp (c * (x - t₀))) x := by
    intro x _
    have : HasDerivAt (fun t => c * (t - t₀)) c x := by
      simpa using ((hasDerivAt_id x).sub_const t₀).const_mul c
    convert ((this.exp).div_const c).const_mul (M.μ * X.I t₀) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h1r : (1 : ℝ) - r ≠ 0 := sub_ne_zero.2 (Ne.symm hr1)
  have hneg : -((1 - r) * (M.θ + M.μ) * (t₁ - t₀)) = c * (t₁ - t₀) := by rw [hc]; ring
  rw [hneg]
  simp only [sub_self, mul_zero, exp_zero]
  rw [hc]
  field_simp
  ring

/-- **Casualties under `𝓡₀ = 1` grow linearly.** Under the hypotheses of
`hasDerivAt_totalPopulation` and `I_eq_of_reproductionNumber_eq` with `r = 1` and `t₀ ≤ t₁`,
the decrease of the total population from `t₀` to `t₁` is `μ (t₁ - t₀) I(t₀)`.

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, the text after eq. (2.13). -/
theorem totalPopulation_sub_of_reproductionNumber_eq_one (hX : M.IsSolution p Tend X)
    (hR : ContDiff ℝ 1 (Function.uncurry X.R)) (hV : ∀ j, ContDiff ℝ 1 (Function.uncurry (X.V j)))
    (hρR : Continuous M.ρR) (hρV : ∀ j, Continuous (M.ρV j)) (hTR : 0 ≤ M.TR)
    (hT : ∀ j, 0 ≤ M.T j) (hθμ : M.θ + M.μ ≠ 0) {t₀ t₁ : ℝ} (h₀ : 0 ≤ t₀) (h₀₁ : t₀ ≤ t₁)
    (h₁ : t₁ ≤ Tend) (hr : ∀ s ∈ Icc t₀ t₁, M.reproductionNumber X s = 1) :
    M.totalPopulation X t₀ - M.totalPopulation X t₁ = M.μ * (t₁ - t₀) * X.I t₀ := by
  rw [hX.totalPopulation_sub_eq_integral hR hV hρR hρV hTR hT h₀ h₀₁ h₁]
  have hI := hX.I_eq_of_reproductionNumber_eq hθμ h₀ h₁ hr
  rw [intervalIntegral.integral_congr (g := fun _ => M.μ * X.I t₀) (fun t htt => by
      rw [uIcc_of_le h₀₁] at htt
      simp only [hI t htt, sub_self, zero_mul, exp_zero, mul_one])]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

end IsSolution

/-- **Reduction to the classical SIR model.** Without vaccines (`m = 0`), with `ρ_R = 0` and no
return flux (`R(t, T_R) = 0` for `t ∈ [0, Tend]`, which stands in for the source's
`T_R → ∞`), a solution satisfies `S' = -ρ_S I S` and `I' = ρ_S I S - (θ + μ) I` on
`[0, Tend]`.

Source: R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple
vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1,
doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, eq. (2.1) and the text after eq. (2.3).
-/
theorem IsSolution.sir {M : Model 0} {p : Fin 0 → ℝ → ℝ} {Tend : ℝ} {X : Trajectory 0}
    (hX : M.IsSolution p Tend X) (hρR : M.ρR = 0) (hR : ∀ t ∈ Icc 0 Tend, X.R t M.TR = 0)
    {t : ℝ} (ht : t ∈ Icc 0 Tend) :
    HasDerivWithinAt X.S (-(M.ρS * X.I t * X.S t)) (Icc 0 Tend) t ∧
      HasDerivWithinAt X.I (M.ρS * X.I t * X.S t - (M.θ + M.μ) * X.I t) (Icc 0 Tend) t := by
  constructor
  · convert hX.hasDerivWithinAt_S t ht using 1
    simp [hR t ht]
  · convert hX.hasDerivWithinAt_I t ht using 1
    simp only [weightedSusceptibles, hρR, Pi.zero_apply, zero_mul, intervalIntegral.integral_zero,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    ring

end Model

end Domains.Biology.Epidemiology.TimeSinceImmunizationSIR
