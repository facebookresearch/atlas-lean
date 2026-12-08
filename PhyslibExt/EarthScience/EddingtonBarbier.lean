/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Eddington–Barbier relation

In a semi-infinite plane-parallel atmosphere with optical depth `t ≥ 0` increasing inward,
let `S` be continuous on `Ici 0` with `|S t| ≤ C * (1 + t)` for some `C` and all `t ≥ 0`,
and let `I` be differentiable on `Ici 0`, with a right derivative at the surface.
For direction `0 < μ ≤ 1`, the emergent intensity is the source integral
`I 0 = ∫ t in Ici 0, S t * exp (-t / μ) / μ`, proved from the transfer equation
`μ * I' = I - S` by the integrating-factor identity
`d/dt (exp (-t / μ) * I t) = -(S t * exp (-t / μ) / μ)` on `(0, ∞)` and the decay
condition at infinity. For an affine source `S t = a + b * t`, the zeroth and first
exponential moments give `I 0 = a + b * μ = S μ`, the emergent flux
`F = 2 * π * ∫ ν in 0..1, I₀ ν * ν = π * (a + 2 * b / 3) = π * S (2 / 3)`, and the
limb-darkening quotient `I₀ ν / I₀ 1 = (a + b * ν) / (a + b)`.

## Main results

- `WantedExt.Physics.eddington_barbier`: the Eddington–Barbier relation above.

The private lemmas `WantedExt.Physics.exp_weight_le` and
`WantedExt.Physics.integrableOn_source_mul_exp` establish convergence;
`WantedExt.Physics.weighted_hasDerivAt` and `WantedExt.Physics.weighted_continuousOn`
establish the integrating-factor identity. `WantedExt.Physics.base_moment_zero`,
`WantedExt.Physics.base_moment_one`, and `WantedExt.Physics.source_integral_affine`
evaluate the affine source integral, using `WantedExt.Physics.antideriv_one_hasDerivAt`
and `WantedExt.Physics.antideriv_one_tendsto` for the first moment.

## References

Sources: S. Srinivasan, *Stellar Atmospheres*, lecture notes, Instituto de Radioastronomía y
Astrofísica, Universidad Nacional Autónoma de México (2020),
[Lecture 05](https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture05.pdf),
slide “Emergent intensity from atmosphere” (slide 12, intensity relation in the gray Eddington
atmosphere), and
[Lecture 10](https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture10.pdf),
the flux relation and Eddington–Milne model. The quotient follows by dividing the intensity
relation by its value at `ν = 1`; neither lecture states it in this form.
-/

@[expose] public section

namespace PhyslibExt.Physics

open Filter MeasureTheory Set
open scoped Topology

/-- `WantedExt.Physics.exp_weight_le` gives pointwise exponential domination:
for `0 < c` and `0 ≤ t`,
`(1 + t) * exp (-c * t) ≤ (1 + 2 / c) * exp (-(c / 2) * t)`. Since `x ≤ exp x` gives
both `1 ≤ exp ((c / 2) * t)` and `(c / 2) * t ≤ exp ((c / 2) * t)`, the combination
`1 + t ≤ (1 + 2 / c) * exp ((c / 2) * t)` follows, and multiplying by `exp (-c * t)`
gives the claim. -/
private theorem exp_weight_le (c t : ℝ) (hc : 0 < c) (ht : 0 ≤ t) :
    (1 + t) * Real.exp (-c * t) ≤ (1 + 2 / c) * Real.exp (-(c / 2) * t) := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hE1 : (1 : ℝ) ≤ Real.exp ((c / 2) * t) := by
    have h := Real.add_one_le_exp ((c / 2) * t)
    have hnn : (0 : ℝ) ≤ (c / 2) * t := by positivity
    linarith
  have hE2 : (c / 2) * t ≤ Real.exp ((c / 2) * t) := by
    have h := Real.add_one_le_exp ((c / 2) * t)
    linarith
  have hcc : (2 / c) * ((c / 2) * t) = t := by field_simp
  have hkey : (1 : ℝ) + t ≤ (1 + 2 / c) * Real.exp ((c / 2) * t) := by
    have hmul : (2 / c) * ((c / 2) * t) ≤ (2 / c) * Real.exp ((c / 2) * t) :=
      mul_le_mul_of_nonneg_left hE2 (by positivity)
    calc (1 : ℝ) + t = 1 + (2 / c) * ((c / 2) * t) := by rw [hcc]
      _ ≤ Real.exp ((c / 2) * t) + (2 / c) * Real.exp ((c / 2) * t) :=
        add_le_add hE1 hmul
      _ = (1 + 2 / c) * Real.exp ((c / 2) * t) := by ring
  have hEmul : Real.exp ((c / 2) * t) * Real.exp (-c * t)
      = Real.exp (-(c / 2) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (1 + t) * Real.exp (-c * t)
      ≤ ((1 + 2 / c) * Real.exp ((c / 2) * t)) * Real.exp (-c * t) :=
        mul_le_mul_of_nonneg_right hkey (le_of_lt (Real.exp_pos _))
    _ = (1 + 2 / c) * Real.exp (-(c / 2) * t) := by rw [mul_assoc, hEmul]

/-- `WantedExt.Physics.integrableOn_source_mul_exp` gives integrability against the
exponential weight for a source of at most linear growth:
for `0 < ν`, a source `S` continuous on `Ici 0` with `‖S t‖ ≤ C * (1 + t)` there and
`0 ≤ C` has `S t * exp (-t / ν) / ν` integrable on `Ici 0`. The domination is by a
slower exponential via `WantedExt.Physics.exp_weight_le`. -/
private theorem integrableOn_source_mul_exp (S : ℝ → ℝ) (ν C : ℝ) (hν : 0 < ν)
    (hS : ContinuousOn S (Ici 0))
    (hbound : ∀ t ∈ Ici (0 : ℝ), ‖S t‖ ≤ C * (1 + t)) (hC : 0 ≤ C) :
    IntegrableOn (fun t => S t * Real.exp (-t / ν) / ν) (Ici 0) := by
  have hν0 : ν ≠ 0 := ne_of_gt hν
  have hc : (0 : ℝ) < 1 / ν := by positivity
  have hexp : ∀ t : ℝ, Real.exp (-t / ν) = Real.exp ((-(1 / ν)) * t) := by
    intro t; congr 1; ring
  have hbase : IntegrableOn (fun x : ℝ => Real.exp ((-((1 / ν) / 2)) * x)) (Ici 0) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_exp_mul_Ioi (by linarith [hc] : -((1 / ν) / 2) < 0) 0)
  have hbaseI : Integrable (fun x : ℝ => Real.exp ((-((1 / ν) / 2)) * x))
      (volume.restrict (Ici 0)) := hbase
  have hdom : IntegrableOn
      (fun t : ℝ => (C * (1 + 2 * ν) / ν) * Real.exp ((-((1 / ν) / 2)) * t)) (Ici 0) :=
    hbaseI.const_mul (C * (1 + 2 * ν) / ν)
  have hdomI : Integrable
      (fun t : ℝ => (C * (1 + 2 * ν) / ν) * Real.exp ((-((1 / ν) / 2)) * t))
      (volume.restrict (Ici 0)) := hdom
  have hcont : ContinuousOn (fun t => S t * Real.exp (-t / ν) / ν) (Ici 0) := by
    have hE : Continuous fun t : ℝ => Real.exp (-t / ν) :=
      Real.continuous_exp.comp (continuous_id'.neg.div_const ν)
    exact (hS.mul hE.continuousOn).div_const ν
  have hmeas : AEStronglyMeasurable (fun t => S t * Real.exp (-t / ν) / ν)
      (volume.restrict (Ici 0)) :=
    hcont.aestronglyMeasurable measurableSet_Ici
  have hpoint : ∀ t ∈ Ici (0 : ℝ), ‖S t * Real.exp (-t / ν) / ν‖
      ≤ (C * (1 + 2 * ν) / ν) * Real.exp ((-((1 / ν) / 2)) * t) := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := ht
    rw [hexp t]
    have hnorm : ‖S t * Real.exp ((-(1 / ν)) * t) / ν‖
        = ‖S t‖ * Real.exp ((-(1 / ν)) * t) / ν := by
      simp only [norm_div, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        abs_of_pos hν]
    rw [hnorm]
    have hw := exp_weight_le (1 / ν) t hc ht0
    have h2c : (2 : ℝ) / (1 / ν) = 2 * ν := by field_simp
    rw [h2c] at hw
    have hCν : (0 : ℝ) ≤ C / ν := by positivity
    have hstep : (C / ν) * ((1 + t) * Real.exp ((-(1 / ν)) * t))
        ≤ (C / ν) * ((1 + 2 * ν) * Real.exp ((-((1 / ν) / 2)) * t)) :=
      mul_le_mul_of_nonneg_left hw hCν
    have hLHS : (C / ν) * ((1 + t) * Real.exp ((-(1 / ν)) * t))
        = (C * (1 + t)) * Real.exp ((-(1 / ν)) * t) / ν := by ring
    have hRHS : (C / ν) * ((1 + 2 * ν) * Real.exp ((-((1 / ν) / 2)) * t))
        = (C * (1 + 2 * ν) / ν) * Real.exp ((-((1 / ν) / 2)) * t) := by ring
    rw [hLHS, hRHS] at hstep
    have hle : ‖S t‖ * Real.exp ((-(1 / ν)) * t) / ν
        ≤ (C * (1 + t)) * Real.exp ((-(1 / ν)) * t) / ν := by
      rw [div_le_div_iff_of_pos_right hν]
      exact mul_le_mul_of_nonneg_right (hbound t ht) (le_of_lt (Real.exp_pos _))
    exact hle.trans hstep
  have hae : ∀ᵐ t ∂(volume.restrict (Ici 0)), ‖S t * Real.exp (-t / ν) / ν‖
      ≤ (C * (1 + 2 * ν) / ν) * Real.exp ((-((1 / ν) / 2)) * t) :=
    (ae_restrict_mem measurableSet_Ici).mono (fun t ht => hpoint t ht)
  exact MeasureTheory.Integrable.mono' hdomI hmeas hae

/-- `WantedExt.Physics.weighted_hasDerivAt` applies the product rule along a solution:
for `t ∈ Ioi 0`, the weighted intensity
`F t = exp (-t / μ) * I t` has derivative `-(S t * exp (-t / μ) / μ)`, using the
equation `μ * I' = I - S` with `I'` the derivative within `Ici 0` (which equals the
ordinary derivative at `t > 0`). -/
private theorem weighted_hasDerivAt (S I : ℝ → ℝ) (μ : ℝ) (hμ : μ ∈ Ioc (0 : ℝ) 1)
    (hI : DifferentiableOn ℝ I (Ici 0))
    (hODE : ∀ t ∈ Ici (0 : ℝ), μ * derivWithin I (Ici 0) t = I t - S t)
    (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
    HasDerivAt (fun t => Real.exp (-t / μ) * I t) (-(S t * Real.exp (-t / μ) / μ)) t := by
  have hμ0 : (0 : ℝ) < μ := hμ.1
  have hμ0' : μ ≠ 0 := ne_of_gt hμ0
  have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
  have hmem : Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds ht
  have hdiff : DifferentiableAt ℝ I t := (hI t ht0).differentiableAt hmem
  have hderiv : derivWithin I (Ici 0) t = deriv I t := derivWithin_of_mem_nhds hmem
  have hI' : HasDerivAt I (derivWithin I (Ici 0) t) t := by
    rw [hderiv]; exact hdiff.hasDerivAt
  have hE : HasDerivAt (fun t : ℝ => Real.exp (-t / μ))
      (Real.exp (-t / μ) * (-1 / μ)) t :=
    ((hasDerivAt_id t).neg.div_const μ).exp
  have hmul := hE.mul hI'
  have hode := hODE t ht0
  have hdw : derivWithin I (Ici 0) t = (I t - S t) / μ := by
    rw [← hode]; field_simp
  have hval : Real.exp (-t / μ) * (-1 / μ) * I t
      + Real.exp (-t / μ) * derivWithin I (Ici 0) t
      = -(S t * Real.exp (-t / μ) / μ) := by
    rw [hdw]; field_simp; ring
  rw [← hval]; exact hmul

/-- `WantedExt.Physics.weighted_continuousOn` shows that the weighted intensity
`F t = exp (-t / μ) * I t` is continuous on `Ici 0` when `I`
is differentiable there. -/
private theorem weighted_continuousOn (I : ℝ → ℝ) (μ : ℝ)
    (hI : DifferentiableOn ℝ I (Ici 0)) :
    ContinuousOn (fun t => Real.exp (-t / μ) * I t) (Ici 0) := by
  have hE : Continuous fun t : ℝ => Real.exp (-t / μ) :=
    Real.continuous_exp.comp (continuous_id'.neg.div_const μ)
  exact hE.continuousOn.mul hI.continuousOn

/-- `WantedExt.Physics.antideriv_one_hasDerivAt` differentiates the first-moment
antiderivative: for `0 < ν`, the function
`F t = -((t + ν) * exp (-t / ν))` has derivative `t * exp (-t / ν) / ν` at every `x`. -/
private theorem antideriv_one_hasDerivAt (ν x : ℝ) (hν : 0 < ν) :
    HasDerivAt (fun t => -((t + ν) * Real.exp (-t / ν)))
      (x * Real.exp (-x / ν) / ν) x := by
  have hν0 : ν ≠ 0 := ne_of_gt hν
  have h1 : HasDerivAt (fun t : ℝ => t + ν) 1 x := by
    have h := (hasDerivAt_id' x).add (hasDerivAt_const x ν)
    rwa [add_zero] at h
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t / ν))
      (Real.exp (-x / ν) * (-1 / ν)) x :=
    ((hasDerivAt_id x).neg.div_const ν).exp
  have hmul := h1.mul h2
  have hval : -(1 * Real.exp (-x / ν) + (x + ν) * (Real.exp (-x / ν) * (-1 / ν)))
      = x * Real.exp (-x / ν) / ν := by
    field_simp; ring
  rw [← hval]; exact hmul.neg

/-- `WantedExt.Physics.antideriv_one_tendsto` shows that the first-moment antiderivative
vanishes at infinity: for `0 < ν`,
`-((t + ν) * exp (-t / ν)) → 0`, since `(t + ν) * exp (-t / ν)` is `ν` times
`((t / ν) * exp (-(t / ν)) + exp (-(t / ν)))` and both summands vanish. -/
private theorem antideriv_one_tendsto (ν : ℝ) (hν : 0 < ν) :
    Filter.Tendsto (fun t => -((t + ν) * Real.exp (-t / ν))) Filter.atTop (𝓝 0) := by
  have hν0 : ν ≠ 0 := ne_of_gt hν
  have hdiv : Filter.Tendsto (fun t : ℝ => t / ν) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const hν tendsto_id
  have hpow := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hdiv
  have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hdiv
  have hcomb := hpow.add hexp
  have hlim : Filter.Tendsto
      (fun t : ℝ => ν * (((t / ν) ^ 1 * Real.exp (-(t / ν))) + Real.exp (-(t / ν))))
      Filter.atTop (𝓝 0) := by
    have h := hcomb.const_mul ν
    simpa using h
  have hcongr : (fun t : ℝ => ν * (((t / ν) ^ 1 * Real.exp (-(t / ν))) + Real.exp (-(t / ν))))
      = fun t => (t + ν) * Real.exp (-t / ν) := by
    funext t
    have hexp : -(t / ν) = -t / ν := by ring
    rw [hexp, pow_one]
    field_simp
  rw [hcongr] at hlim
  simpa using hlim.neg

/-- `WantedExt.Physics.base_moment_zero` evaluates the zeroth exponential moment: for `0 < ν`,
`∫ t in Ici 0, 1 * exp (-t / ν) / ν = 1`. -/
private theorem base_moment_zero (ν : ℝ) (hν : 0 < ν) :
    (∫ t in Ici (0 : ℝ), (1 : ℝ) * Real.exp (-t / ν) / ν) = 1 := by
  have hν0 : ν ≠ 0 := ne_of_gt hν
  have hcongr : (fun t : ℝ => (1 : ℝ) * Real.exp (-t / ν) / ν)
      = fun t => (1 / ν) • Real.exp ((-(1 / ν)) * t) := by
    funext t
    have hexp : -t / ν = (-(1 / ν)) * t := by ring
    rw [hexp, smul_eq_mul]
    ring
  have hneg : (-(1 / ν) : ℝ) < 0 := by
    have h : (0 : ℝ) < 1 / ν := one_div_pos.mpr hν
    linarith
  have hval := integral_exp_mul_Ioi (a := -(1 / ν)) hneg 0
  have hmul : (∫ t in Ici (0 : ℝ), (1 / ν) • Real.exp ((-(1 / ν)) * t))
      = (1 / ν) • ∫ t in Ioi (0 : ℝ), Real.exp ((-(1 / ν)) * t) := by
    have h1 : (∫ t in Ici (0 : ℝ), (1 / ν) • Real.exp ((-(1 / ν)) * t))
        = ∫ t in Ioi (0 : ℝ), (1 / ν) • Real.exp ((-(1 / ν)) * t) :=
      integral_Ici_eq_integral_Ioi
    have h2 : (∫ t in Ioi (0 : ℝ), (1 / ν) • Real.exp ((-(1 / ν)) * t))
        = (1 / ν) • ∫ t in Ioi (0 : ℝ), Real.exp ((-(1 / ν)) * t) :=
      integral_const_mul (1 / ν) (fun t : ℝ => Real.exp ((-(1 / ν)) * t))
    exact h1.trans h2
  rw [hcongr, hmul, hval]
  simp only [mul_zero, Real.exp_zero, smul_eq_mul]
  field_simp

/-- `WantedExt.Physics.base_moment_one` evaluates the first exponential moment:
for `0 < ν`, `∫ t in Ici 0, t * exp (-t / ν) / ν = ν`.
This is the specialization of `Real.integral_rpow_mul_exp_neg_mul_Ioi` at exponent `2`
and rate `1 / ν`, together with `Real.Gamma_two`. Here it follows from the improper FTC
with antiderivative `F t = -((t + ν) * exp (-t / ν))`. -/
private theorem base_moment_one (ν : ℝ) (hν : 0 < ν) :
    (∫ t in Ici (0 : ℝ), t * Real.exp (-t / ν) / ν) = ν := by
  have hν0 : ν ≠ 0 := ne_of_gt hν
  have hcont : ContinuousWithinAt (fun t => -((t + ν) * Real.exp (-t / ν))) (Ici 0) 0 := by
    have hE : Continuous fun t : ℝ => Real.exp (-t / ν) :=
      Real.continuous_exp.comp (continuous_id'.neg.div_const ν)
    have hmul : Continuous fun t : ℝ => (t + ν) * Real.exp (-t / ν) :=
      (continuous_id'.add continuous_const).mul hE
    exact hmul.neg.continuousWithinAt
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t => -((t + ν) * Real.exp (-t / ν))) (x * Real.exp (-x / ν) / ν) x :=
    fun x _ => antideriv_one_hasDerivAt ν x hν
  have hint : IntegrableOn (fun t => t * Real.exp (-t / ν) / ν) (Ioi 0) :=
    Iff.mp integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_source_mul_exp (fun t => t) ν 1 hν continuous_id'.continuousOn
        (fun t ht => by
          have ht0 : (0 : ℝ) ≤ t := ht
          change ‖t‖ ≤ 1 * (1 + t)
          rw [Real.norm_eq_abs, abs_of_nonneg ht0]
          linarith)
        zero_le_one)
  have hlim := antideriv_one_tendsto ν hν
  have hFTC := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
    (f := fun t => -((t + ν) * Real.exp (-t / ν)))
    (f' := fun t => t * Real.exp (-t / ν) / ν) (a := 0) (m := 0) hcont hderiv hint hlim
  have hFTC' : (∫ x in Ioi (0 : ℝ), x * Real.exp (-x / ν) / ν)
      = 0 - (-((0 + ν) * Real.exp (-0 / ν))) := hFTC
  rw [integral_Ici_eq_integral_Ioi, hFTC']
  simp

/-- `WantedExt.Physics.source_integral_affine` evaluates the source integral for an affine
source: if `S t = a + b * t` on
`Ici 0` and `0 < ν`, then `∫ t in Ici 0, S t * exp (-t / ν) / ν = a + b * ν`, from the
zeroth and first exponential moments. -/
private theorem source_integral_affine (S : ℝ → ℝ) (ν a b : ℝ) (hν : 0 < ν)
    (hlinear : ∀ t ∈ Ici (0 : ℝ), S t = a + b * t) :
    (∫ t in Ici (0 : ℝ), S t * Real.exp (-t / ν) / ν) = a + b * ν := by
  have hν0 : ν ≠ 0 := ne_of_gt hν
  have hint0 : IntegrableOn (fun t : ℝ => (1 : ℝ) * Real.exp (-t / ν) / ν) (Ici 0) :=
    integrableOn_source_mul_exp (fun _ => 1) ν 1 hν continuous_const.continuousOn
      (fun t ht => by
        have ht0 : (0 : ℝ) ≤ t := ht
        change ‖(1 : ℝ)‖ ≤ 1 * (1 + t)
        rw [norm_one]
        linarith)
      zero_le_one
  have hint1 : IntegrableOn (fun t : ℝ => t * Real.exp (-t / ν) / ν) (Ici 0) :=
    integrableOn_source_mul_exp (fun t => t) ν 1 hν continuous_id'.continuousOn
      (fun t ht => by
        have ht0 : (0 : ℝ) ≤ t := ht
        change ‖t‖ ≤ 1 * (1 + t)
        rw [Real.norm_eq_abs, abs_of_nonneg ht0]
        linarith)
      zero_le_one
  have hint0I : Integrable (fun t : ℝ => (1 : ℝ) * Real.exp (-t / ν) / ν)
      (volume.restrict (Ici 0)) := hint0
  have hint1I : Integrable (fun t : ℝ => t * Real.exp (-t / ν) / ν)
      (volume.restrict (Ici 0)) := hint1
  have hA := hint0I.const_mul a
  have hB := hint1I.const_mul b
  have hcongr : (∫ t in Ici (0 : ℝ), S t * Real.exp (-t / ν) / ν)
      = ∫ t in Ici (0 : ℝ),
        (a * ((1 : ℝ) * Real.exp (-t / ν) / ν) + b * (t * Real.exp (-t / ν) / ν)) := by
    apply setIntegral_congr_ae measurableSet_Ici
    exact Eventually.of_forall (fun t ht => by rw [hlinear t ht]; ring)
  have hadd : (∫ t in Ici (0 : ℝ),
        (a * ((1 : ℝ) * Real.exp (-t / ν) / ν) + b * (t * Real.exp (-t / ν) / ν)))
      = (∫ t in Ici (0 : ℝ), a * ((1 : ℝ) * Real.exp (-t / ν) / ν))
        + ∫ t in Ici (0 : ℝ), b * (t * Real.exp (-t / ν) / ν) :=
    integral_add hA hB
  have hmulA : (∫ t in Ici (0 : ℝ), a * ((1 : ℝ) * Real.exp (-t / ν) / ν))
      = a * (∫ t in Ici (0 : ℝ), (1 : ℝ) * Real.exp (-t / ν) / ν) := by
    have h := integral_const_mul a (fun t : ℝ => (1 : ℝ) * Real.exp (-t / ν) / ν)
      (μ := volume.restrict (Ici 0))
    simpa only [smul_eq_mul] using h
  have hmulB : (∫ t in Ici (0 : ℝ), b * (t * Real.exp (-t / ν) / ν))
      = b * (∫ t in Ici (0 : ℝ), t * Real.exp (-t / ν) / ν) := by
    have h := integral_const_mul b (fun t : ℝ => t * Real.exp (-t / ν) / ν)
      (μ := volume.restrict (Ici 0))
    simpa only [smul_eq_mul] using h
  rw [hcongr, hadd, hmulA, hmulB, base_moment_zero ν hν, base_moment_one ν hν]
  ring

/-- In a semi-infinite plane-parallel atmosphere, let optical depth `t ≥ 0` increase inward.
For `0 < μ ≤ 1`, a continuous source `S` of at most linear growth and a differentiable intensity
`I` satisfying `μ * I' = I - S` and `exp (-t / μ) * I t → 0` have emergent intensity
`I 0 = ∫ t in Ici 0, S t * exp (-t / μ) / μ`; this integral converges. Derivatives are taken within
`Ici 0`, so the surface derivative is a right derivative. This is the semi-infinite counterpart
of `EarthScience.RadiativeTransfer.explicit_form`.

Write `I₀ ν` for the source integral in direction `ν`. If `S t = a + b * t` for `t ≥ 0`, then
`I 0 = a + b * μ = S μ`, and `I₀ ν = a + b * ν = S ν` for every `0 < ν ≤ 1`. The emergent flux
`F = 2 * π * ∫ ν in 0..1, I₀ ν * ν` equals both `π * (a + 2 * b / 3)` and `π * S (2 / 3)`.
When `a + b ≠ 0`, the limb-darkening quotient is `I₀ ν / I₀ 1 = (a + b * ν) / (a + b)`.
The evaluations at optical depths `μ` and `2 / 3` assume that the source is affine.

Sources: S. Srinivasan, *Stellar Atmospheres*, lecture notes, Instituto de Radioastronomía y
Astrofísica, Universidad Nacional Autónoma de México (2020),
[Lecture 05](https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture05.pdf),
slide “Emergent intensity from atmosphere” (slide 12, intensity relation in the gray Eddington
atmosphere), and
[Lecture 10](https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture10.pdf),
the flux relation and Eddington–Milne model. The quotient follows by dividing the intensity
relation by its value at `ν = 1`; neither lecture states it in this form. -/
public theorem eddington_barbier (S I : ℝ → ℝ) (μ : ℝ) (hμ : μ ∈ Ioc (0 : ℝ) 1)
    (hS : ContinuousOn S (Ici 0))
    (hGrowth : ∃ C : ℝ, ∀ t ∈ Ici (0 : ℝ), |S t| ≤ C * (1 + t))
    (hI : DifferentiableOn ℝ I (Ici 0))
    (hODE : ∀ t ∈ Ici (0 : ℝ), μ * derivWithin I (Ici 0) t = I t - S t)
    (hInfinity : Tendsto (fun t => Real.exp (-t / μ) * I t) atTop (𝓝 0)) :
    let I₀ : ℝ → ℝ := fun ν => ∫ t in Ici (0 : ℝ), S t * Real.exp (-t / ν) / ν
    IntegrableOn (fun t => S t * Real.exp (-t / μ) / μ) (Ici 0) ∧ I 0 = I₀ μ ∧
      ∀ (a b : ℝ) (_hLinear : ∀ t ∈ Ici (0 : ℝ), S t = a + b * t),
        (I 0 = a + b * μ ∧ I 0 = S μ) ∧
        (∀ ν ∈ Ioc (0 : ℝ) 1, I₀ ν = a + b * ν ∧ I₀ ν = S ν) ∧
        IntervalIntegrable (fun ν => I₀ ν * ν) volume 0 1 ∧
        (let F : ℝ := 2 * Real.pi * ∫ ν in (0 : ℝ)..1, I₀ ν * ν
         F = Real.pi * (a + 2 * b / 3) ∧ F = Real.pi * S (2 / 3)) ∧
        (a + b ≠ 0 → ∀ ν ∈ Ioc (0 : ℝ) 1, I₀ ν / I₀ 1 = (a + b * ν) / (a + b)) := by
  intro I₀
  have hμ0 : (0 : ℝ) < μ := hμ.1
  have hμIci : μ ∈ Ici (0 : ℝ) := le_of_lt hμ0
  obtain ⟨C, hCbound⟩ := hGrowth
  have hbound : ∀ t ∈ Ici (0 : ℝ), ‖S t‖ ≤ |C| * (1 + t) := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := ht
    rw [Real.norm_eq_abs]
    calc |S t| ≤ C * (1 + t) := hCbound t ht
      _ ≤ |C| * (1 + t) := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
  have hint : IntegrableOn (fun t => S t * Real.exp (-t / μ) / μ) (Ici 0) :=
    integrableOn_source_mul_exp S μ |C| hμ0 hS hbound (abs_nonneg C)
  have hintIoi : IntegrableOn (fun t => -(S t * Real.exp (-t / μ) / μ)) (Ioi 0) :=
    Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hint.neg
  have hFTC := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
    (f := fun t => Real.exp (-t / μ) * I t)
    (f' := fun t => -(S t * Real.exp (-t / μ) / μ)) (a := 0) (m := 0)
    ((weighted_continuousOn I μ hI).continuousWithinAt self_mem_Ici)
    (fun t ht => weighted_hasDerivAt S I μ hμ hI hODE t ht)
    hintIoi hInfinity
  have hI0 : I 0 = ∫ t in Ici (0 : ℝ), S t * Real.exp (-t / μ) / μ := by
    have hneg : (∫ x in Ioi (0 : ℝ), -(S x * Real.exp (-x / μ) / μ))
        = -∫ x in Ioi (0 : ℝ), S x * Real.exp (-x / μ) / μ :=
      integral_neg _
    have hF0 : Real.exp (-(0 : ℝ) / μ) * I 0 = I 0 := by simp
    have hFTC' : (∫ x in Ioi (0 : ℝ), -(S x * Real.exp (-x / μ) / μ))
        = 0 - Real.exp (-(0 : ℝ) / μ) * I 0 := hFTC
    rw [hneg, hF0] at hFTC'
    have hIoi : I 0 = ∫ x in Ioi (0 : ℝ), S x * Real.exp (-x / μ) / μ := by linarith
    rw [integral_Ici_eq_integral_Ioi]
    exact hIoi
  refine ⟨hint, ?_, fun a b hlinear => ?_⟩
  · change I 0 = ∫ t in Ici (0 : ℝ), S t * Real.exp (-t / μ) / μ
    exact hI0
  · have heval : ∀ ν : ℝ, 0 < ν →
        (∫ t in Ici (0 : ℝ), S t * Real.exp (-t / ν) / ν) = a + b * ν :=
      fun ν hν => source_integral_affine S ν a b hν hlinear
    have hI0ab : I 0 = a + b * μ := hI0.trans (heval μ hμ0)
    have hSμ : S μ = a + b * μ := hlinear μ hμIci
    have hC1 : I 0 = a + b * μ ∧ I 0 = S μ := ⟨hI0ab, by rw [hSμ]; exact hI0ab⟩
    have hC2 : ∀ ν ∈ Ioc (0 : ℝ) 1, I₀ ν = a + b * ν ∧ I₀ ν = S ν := by
      intro ν hν
      have hν0 : (0 : ℝ) < ν := hν.1
      have hνIci : ν ∈ Ici (0 : ℝ) := le_of_lt hν0
      have e1 : I₀ ν = a + b * ν := heval ν hν0
      have hSν : S ν = a + b * ν := hlinear ν hνIci
      exact ⟨e1, by rw [hSν]; exact e1⟩
    have h01 : (0 : ℝ) ≤ 1 := zero_le_one
    have hC3 : IntervalIntegrable (fun ν => I₀ ν * ν) volume 0 1 := by
      have hcont : Continuous fun ν : ℝ => (a + b * ν) * ν := by fun_prop
      have hbase : IntegrableOn (fun ν : ℝ => (a + b * ν) * ν) (Ioc 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h01).mp
          (hcont.intervalIntegrable 0 1)
      have hEq : EqOn (fun ν : ℝ => (a + b * ν) * ν) (fun ν => I₀ ν * ν) (Ioc 0 1) := by
        intro ν hν
        have e1 : I₀ ν = a + b * ν := (hC2 ν hν).1
        change (a + b * ν) * ν = I₀ ν * ν
        rw [e1]
      have hfin : IntegrableOn (fun ν => I₀ ν * ν) (Ioc 0 1) :=
        hbase.congr_fun hEq measurableSet_Ioc
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h01).mpr hfin
    have hJ : (∫ ν in (0 : ℝ)..1, (a + b * ν) * ν) = a / 2 + b / 3 := by
      have hcongr : (fun ν : ℝ => (a + b * ν) * ν) = fun ν => a * ν + b * ν ^ 2 := by
        funext ν; ring
      have hA : IntervalIntegrable (fun ν : ℝ => a * ν) volume 0 1 :=
        (continuous_const.mul continuous_id').intervalIntegrable 0 1
      have hB : IntervalIntegrable (fun ν : ℝ => b * ν ^ 2) volume 0 1 := by
        have h2 : Continuous fun ν : ℝ => ν ^ 2 := by fun_prop
        exact (continuous_const.mul h2).intervalIntegrable 0 1
      have hadd : (∫ ν in (0 : ℝ)..1, (a * ν + b * ν ^ 2))
          = (∫ ν in (0 : ℝ)..1, a * ν) + ∫ ν in (0 : ℝ)..1, b * ν ^ 2 :=
        intervalIntegral.integral_add hA hB
      have hmulA : (∫ ν in (0 : ℝ)..1, a * ν) = a * (1 / 2) := by
        have h : (∫ ν in (0 : ℝ)..1, a * ν) = a * ∫ ν in (0 : ℝ)..1, ν := by
          have h2 : (∫ ν in (0 : ℝ)..1, a • ν) = a • ∫ ν in (0 : ℝ)..1, ν :=
            intervalIntegral.integral_const_mul _ _
          simpa only [smul_eq_mul] using h2
        have hid : (∫ ν in (0 : ℝ)..1, ν) = 1 / 2 := by
          rw [integral_id]; norm_num
        rw [h, hid]
      have hmulB : (∫ ν in (0 : ℝ)..1, b * ν ^ 2) = b * (1 / 3) := by
        have h : (∫ ν in (0 : ℝ)..1, b * ν ^ 2) = b * ∫ ν in (0 : ℝ)..1, ν ^ 2 := by
          have h2 : (∫ ν in (0 : ℝ)..1, b • ν ^ 2) = b • ∫ ν in (0 : ℝ)..1, ν ^ 2 :=
            intervalIntegral.integral_const_mul _ _
          simpa only [smul_eq_mul] using h2
        have hpow : (∫ ν in (0 : ℝ)..1, ν ^ 2) = 1 / 3 := by
          rw [integral_pow]; norm_num
        rw [h, hpow]
      rw [hcongr, hadd, hmulA, hmulB]
      ring
    have hIcongr : (∫ ν in (0 : ℝ)..1, I₀ ν * ν)
        = ∫ ν in (0 : ℝ)..1, (a + b * ν) * ν := by
      rw [intervalIntegral.integral_of_le h01, intervalIntegral.integral_of_le h01]
      apply setIntegral_congr_ae measurableSet_Ioc
      exact Eventually.of_forall (fun ν hν => by
        have e1 : I₀ ν = a + b * ν := (hC2 ν hν).1
        change I₀ ν * ν = (a + b * ν) * ν
        rw [e1])
    have hC4 : (let F : ℝ := 2 * Real.pi * ∫ ν in (0 : ℝ)..1, I₀ ν * ν
        F = Real.pi * (a + 2 * b / 3) ∧ F = Real.pi * S (2 / 3)) := by
      intro F
      have hle23 : (0 : ℝ) ≤ (2 : ℝ) / 3 := by norm_num
      have hS23 : S (2 / 3) = a + b * (2 / 3) := hlinear (2 / 3) hle23
      have hring : Real.pi * (a + 2 * b / 3) = Real.pi * (a + b * (2 / 3)) := by ring
      have hF : F = Real.pi * (a + 2 * b / 3) := by
        change 2 * Real.pi * ∫ ν in (0 : ℝ)..1, I₀ ν * ν = Real.pi * (a + 2 * b / 3)
        rw [hIcongr, hJ]
        ring
      exact ⟨hF, by rw [hS23, ← hring]; exact hF⟩
    have hC5 : a + b ≠ 0 → ∀ ν ∈ Ioc (0 : ℝ) 1,
        I₀ ν / I₀ 1 = (a + b * ν) / (a + b) := by
      intro _ ν hν
      have e1 : I₀ ν = a + b * ν := (hC2 ν hν).1
      have h1mem : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_refl 1⟩
      have e2 : I₀ 1 = a + b * 1 := (hC2 1 h1mem).1
      rw [e1, e2, mul_one]
    exact ⟨hC1, hC2, hC3, hC4, hC5⟩

end PhyslibExt.Physics
