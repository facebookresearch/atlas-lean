/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A truncated gamma component with an atom at the right endpoint

The continuous component is obtained by truncating the Euler gamma integral at `b` and
rescaling by `b`. For `0 < a` and `a < b`, the first moment is `a / b` and the recurrence
for the moment of order `m + 1` subtracts `(m / b) * endpointMass a b`.

See Rempala and Pawlikowska, *Limit Theorems for Hybridization Reactions on Oligonucleotide
Microarrays* (arXiv:0802.1192), Definition 3.1 and the moment identity. We use only the
abstract integral and mixture, with symbolic real parameters. Mathlib's
`Complex.partialGamma_add_one` is the complex counterpart of the real integral recurrence.
-/

open MeasureTheory Set
open scoped ENNReal Interval

namespace ProbabilityTheory.SaturatedGammaMixture

/-- The real lower incomplete gamma integral, with upper endpoint `b`. -/
@[expose] public noncomputable def lowerGamma (a b : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..b, Real.exp (-x) * x ^ (a - 1)

private theorem kernel_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun x : ℝ => Real.exp (-x) * x ^ (a - 1)) volume 0 b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  exact (Real.GammaIntegral_convergent ha).mono_set Ioc_subset_Ioi_self

/-- The normalizer is strictly positive for positive shape and upper endpoint. -/
public theorem lowerGamma_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < lowerGamma a b := by
  unfold lowerGamma
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (kernel_integrable ha hb.le) ?_ hb
  intro x hx
  exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx.1 _)

/-- For `0 < a` and `0 ≤ b`, integration by parts gives
`lowerGamma (a + 1) b = a * lowerGamma a b - Real.exp (-b) * b ^ a`. -/
public theorem lowerGamma_add_one {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    lowerGamma (a + 1) b = a * lowerGamma a b - Real.exp (-b) * b ^ a := by
  have hi := kernel_integrable ha hb
  have hj : IntervalIntegrable (fun x : ℝ => Real.exp (-x) * x ^ a) volume 0 b := by
    simpa only [add_sub_cancel_right] using kernel_integrable (by linarith : 0 < a + 1) hb
  have hc : Continuous (fun x : ℝ => Real.exp (-x) * x ^ a) :=
    continuous_id.neg.rexp.mul (Real.continuous_rpow_const ha.le)
  have hd (x : ℝ) (hx : x ∈ Ioo 0 b) :
      HasDerivAt (fun y : ℝ => Real.exp (-y) * y ^ a)
        (a * (Real.exp (-x) * x ^ (a - 1)) - Real.exp (-x) * x ^ a) x := by
    have h₁ : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have h₂ : HasDerivAt (fun y : ℝ => y ^ a) (a * x ^ (a - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')
    convert h₁.mul h₂ using 1
    ring
  have hsum := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hc.continuousOn hd
    ((hi.const_mul a).sub hj)
  rw [intervalIntegral.integral_sub (hi.const_mul a) hj, intervalIntegral.integral_const_mul,
    Real.zero_rpow ha.ne', mul_zero, sub_zero] at hsum
  unfold lowerGamma
  rw [add_sub_cancel_right]
  linarith

/-- For `0 < a` and `a < b`, the atom at `1` has weight
`b ^ a / (b ^ a + lowerGamma a b * (b - a) * Real.exp b)`. -/
@[expose] public noncomputable def endpointMass (a b : ℝ) : ℝ :=
  b ^ a / (b ^ a + lowerGamma a b * (b - a) * Real.exp b)

private theorem massDenominator_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < b ^ a + lowerGamma a b * (b - a) * Real.exp b := by
  have hb := ha.trans hab
  exact add_pos (Real.rpow_pos_of_pos hb _)
    (mul_pos (mul_pos (lowerGamma_pos ha hb) (sub_pos.mpr hab)) (Real.exp_pos _))

/-- For `0 < a` and `a < b`, the endpoint mass lies strictly between `0` and `1`, so both
components have positive weight. -/
public theorem endpointMass_mem_Ioo {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    endpointMass a b ∈ Ioo (0 : ℝ) 1 := by
  have hb := ha.trans hab
  have hD := massDenominator_pos ha hab
  unfold endpointMass
  exact ⟨div_pos (Real.rpow_pos_of_pos hb _) hD,
    (div_lt_one hD).2 (lt_add_of_pos_right _
      (mul_pos (mul_pos (lowerGamma_pos ha hb) (sub_pos.mpr hab)) (Real.exp_pos _)))⟩

private theorem endpointMass_balance {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (1 - endpointMass a b) * (Real.exp (-b) * b ^ a) / lowerGamma a b =
      (b - a) * endpointMass a b := by
  have hg := (lowerGamma_pos ha (ha.trans hab)).ne'
  have hD := (massDenominator_pos ha hab).ne'
  unfold endpointMass
  rw [Real.exp_neg]
  field_simp [hg, hD, Real.exp_ne_zero]
  ring

/-- For positive shape `a` and endpoint `b`, the continuous component has moment of order `m`
given by `lowerGamma (a + m) b / (lowerGamma a b * b ^ m)`. -/
@[expose] public noncomputable def continuousMoment (a b : ℝ) (m : ℕ) : ℝ :=
  lowerGamma (a + m) b / (lowerGamma a b * b ^ m)

/-- For `0 < a` and `a < b`, the mixture moment of order `m` is
`(1 - endpointMass a b) * continuousMoment a b m + endpointMass a b`. -/
@[expose] public noncomputable def moment (a b : ℝ) (m : ℕ) : ℝ :=
  (1 - endpointMass a b) * continuousMoment a b m + endpointMass a b

/-- Unnormalized gamma kernel, restricted before rescaling to the unit interval. -/
private noncomputable def rawComponent (a b : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 b)).withDensity (fun x => ENNReal.ofReal (Real.exp (-x) * x ^ (a - 1)))

private theorem rawComponent_univ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rawComponent a b univ = ENNReal.ofReal (lowerGamma a b) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 b)] (fun x : ℝ => Real.exp (-x) * x ^ (a - 1)) :=
    (ae_restrict_iff' measurableSet_Ioc).2 <| ae_of_all _ fun x hx =>
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.1.le _)
  rw [rawComponent, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (kernel_integrable ha hb.le).1 hnn,
    ← intervalIntegral.integral_of_le hb.le]
  rfl

/-- Normalize the truncated gamma kernel and send `x` to `x / b`. -/
public noncomputable def continuousLaw (a b : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (lowerGamma a b))⁻¹ • Measure.map (fun x : ℝ => x / b) (rawComponent a b)

/-- For `0 < a` and `a < b`, the mixture law combines the normalized continuous component
with weight `1 - endpointMass a b` and an atom at `1` with weight `endpointMass a b`. -/
public noncomputable def law (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - endpointMass a b) • continuousLaw a b +
    ENNReal.ofReal (endpointMass a b) • Measure.dirac 1

/-- The continuous component maps the measure with unnormalized density
`Real.exp (-x) * x ^ (a - 1)` on `Ioc 0 b` by `fun x => x / b` and scales it by
`(ENNReal.ofReal (lowerGamma a b))⁻¹`. -/
public theorem continuousLaw_def (a b : ℝ) : continuousLaw a b =
    (ENNReal.ofReal (lowerGamma a b))⁻¹ • Measure.map (fun x : ℝ => x / b)
      ((volume.restrict (Ioc 0 b)).withDensity
        (fun x => ENNReal.ofReal (Real.exp (-x) * x ^ (a - 1)))) := by
  rw [continuousLaw, rawComponent]

/-- The law adds the continuous component scaled by `ENNReal.ofReal (1 - endpointMass a b)`
and the point mass at `1` scaled by `ENNReal.ofReal (endpointMass a b)`. -/
public theorem law_def (a b : ℝ) : law a b =
    ENNReal.ofReal (1 - endpointMass a b) • continuousLaw a b +
      ENNReal.ofReal (endpointMass a b) • Measure.dirac 1 := by
  rw [law]

/-- The continuous component has total mass one for positive shape and endpoint. -/
public theorem continuousLaw_univ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    continuousLaw a b univ = 1 := by
  have hm : Measurable (fun x : ℝ => x / b) := by fun_prop
  rw [continuousLaw, smul_apply, Measure.map_apply hm MeasurableSet.univ, preimage_univ,
    rawComponent_univ ha hb, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp [lowerGamma_pos ha hb]) ENNReal.ofReal_ne_top

/-- For `0 < a < b`, the two components give a probability measure. -/
public theorem isProbabilityMeasure_law {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsProbabilityMeasure (law a b) := by
  have hp := endpointMass_mem_Ioo ha hab
  refine ⟨?_⟩
  rw [law, add_apply, smul_apply, smul_apply,
    continuousLaw_univ ha (ha.trans hab), Measure.dirac_apply_of_mem (mem_univ _)]
  simp only [smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp.2.le) hp.1.le, sub_add_cancel, ENNReal.ofReal_one]

private theorem continuousLaw_one {a b : ℝ} (hb : 0 < b) :
    continuousLaw a b ({1} : Set ℝ) = 0 := by
  have hm : Measurable (fun x : ℝ => x / b) := by fun_prop
  have pre : (fun x : ℝ => x / b) ⁻¹' ({1} : Set ℝ) = {b} := by
    ext x
    simp [div_eq_iff hb.ne']
  rw [continuousLaw, smul_apply, Measure.map_apply hm (measurableSet_singleton 1), pre]
  have hz : rawComponent a b ({b} : Set ℝ) = 0 :=
    (withDensity_absolutelyContinuous _ _) (by simp)
  rw [hz, smul_zero]

/-- For `0 < b`, the law gives the singleton `{1}` mass `ENNReal.ofReal (endpointMass a b)`. -/
public theorem law_one {a b : ℝ} (hb : 0 < b) :
    law a b ({1} : Set ℝ) = ENNReal.ofReal (endpointMass a b) := by
  rw [law, add_apply, smul_apply, smul_apply, continuousLaw_one hb,
    Measure.dirac_apply_of_mem (mem_singleton 1)]
  simp [smul_eq_mul]

/-- The weighted integral expression for an observable in the original coordinates,
with the atom contributing `endpointMass a b * f 1`. -/
@[expose] public noncomputable def expectation (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  (1 - endpointMass a b) *
      ((∫ x in (0 : ℝ)..b, Real.exp (-x) * x ^ (a - 1) * f (x / b)) / lowerGamma a b) +
    endpointMass a b * f 1

/-- For `0 < a` and `0 < b` and any natural `m`,
`expectation a b (fun x => x ^ m) = moment a b m`. -/
public theorem expectation_pow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    expectation a b (fun x : ℝ => x ^ m) = moment a b m := by
  have hI : (∫ x in (0 : ℝ)..b, Real.exp (-x) * x ^ (a - 1) * (x / b) ^ m) =
      (b ^ m)⁻¹ * lowerGamma (a + m) b := by
    rw [lowerGamma, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le hb.le fun x hx => ?_
    rw [div_pow, show a + (m : ℝ) - 1 = a - 1 + m by ring, Real.rpow_add hx.1,
      Real.rpow_natCast]
    ring
  simp only [expectation, moment, continuousMoment, one_pow, mul_one, hI]
  field_simp [(lowerGamma_pos ha hb).ne', hb.ne']

private theorem kernel_ofReal_measurable (a : ℝ) :
    Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-x) * x ^ (a - 1))) := by
  fun_prop

private theorem kernel_nonneg_ae (a b : ℝ) :
    0 ≤ᵐ[volume.restrict (Ioc 0 b)] (fun x : ℝ => Real.exp (-x) * x ^ (a - 1)) :=
  (ae_restrict_iff' measurableSet_Ioc).2 <| ae_of_all _ fun _ hx =>
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.1.le _)

private theorem rawComponent_pow_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    Integrable (fun x : ℝ => (x / b) ^ m) (rawComponent a b) := by
  unfold rawComponent
  refine (integrable_withDensity_iff (kernel_ofReal_measurable a)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2 ?_
  have hp : Continuous (fun x : ℝ => (x / b) ^ m) := by fun_prop
  have hi := (kernel_integrable ha hb.le).continuousOn_mul hp.continuousOn
  refine hi.1.congr ?_
  filter_upwards [kernel_nonneg_ae a b] with x hx
  rw [ENNReal.toReal_ofReal hx, mul_comm]

private theorem continuousLaw_pow_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    Integrable (fun x : ℝ => x ^ m) (continuousLaw a b) := by
  have hmap : Measurable (fun x : ℝ => x / b) := by fun_prop
  have hpow : Measurable (fun x : ℝ => x ^ m) := by fun_prop
  have h := (integrable_map_measure hpow.aestronglyMeasurable hmap.aemeasurable).2
    (rawComponent_pow_integrable ha hb m)
  apply h.smul_measure
  exact ENNReal.inv_ne_top.2 (by simp [lowerGamma_pos ha hb])

private theorem integral_continuousLaw_pow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    (∫ x, x ^ m ∂continuousLaw a b) =
      (∫ x in (0 : ℝ)..b, Real.exp (-x) * x ^ (a - 1) * (x / b) ^ m) / lowerGamma a b := by
  have hmap : Measurable (fun x : ℝ => x / b) := by fun_prop
  have hpow : StronglyMeasurable (fun x : ℝ => x ^ m) := by fun_prop
  have hraw : (∫ x, (x / b) ^ m ∂rawComponent a b) =
      ∫ x in (0 : ℝ)..b, Real.exp (-x) * x ^ (a - 1) * (x / b) ^ m := by
    rw [rawComponent, integral_withDensity_eq_integral_toReal_smul (kernel_ofReal_measurable a)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), intervalIntegral.integral_of_le hb.le]
    refine integral_congr_ae ?_
    filter_upwards [kernel_nonneg_ae a b] with x hx
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul]
  rw [continuousLaw, integral_smul_measure, integral_map_of_stronglyMeasurable hmap hpow, hraw,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (lowerGamma_pos ha hb).le, smul_eq_mul,
    div_eq_inv_mul]

/-- For `0 < a` and `a < b` and any natural `m`, the integral of `x ^ m` against `law a b`
is `moment a b m`. -/
public theorem integral_pow_law {a b : ℝ} (ha : 0 < a) (hab : a < b) (m : ℕ) :
    (∫ x, x ^ m ∂law a b) = moment a b m := by
  have hb := ha.trans hab
  have hp := endpointMass_mem_Ioo ha hab
  have hc := (continuousLaw_pow_integrable ha hb m).smul_measure (c := ENNReal.ofReal
    (1 - endpointMass a b)) ENNReal.ofReal_ne_top
  have hd : Integrable (fun x : ℝ => x ^ m) (Measure.dirac 1) := integrable_dirac (by simp)
  have hd' := hd.smul_measure (c := ENNReal.ofReal (endpointMass a b)) ENNReal.ofReal_ne_top
  rw [law, integral_add_measure hc hd', integral_smul_measure, integral_smul_measure,
    integral_continuousLaw_pow ha hb m, integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2.le), ENNReal.toReal_ofReal hp.1.le]
  simpa only [smul_eq_mul, expectation] using expectation_pow ha hb m

private theorem continuousMoment_succ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    continuousMoment a b (m + 1) = (a + m) / b * continuousMoment a b m -
      (Real.exp (-b) * b ^ a) / (lowerGamma a b * b) := by
  have hg := (lowerGamma_pos ha hb).ne'
  simp only [continuousMoment, Nat.cast_succ, ← add_assoc, pow_succ]
  rw [lowerGamma_add_one (by positivity) hb.le, Real.rpow_add hb, Real.rpow_natCast]
  field_simp [hg, hb.ne']

/-- For `0 < a` and `0 < b`, the zeroth moment is `1`. -/
public theorem moment_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : moment a b 0 = 1 := by
  simp [moment, continuousMoment, (lowerGamma_pos ha hb).ne']

/-- For `0 < a` and `a < b` and any natural `m`, the moments satisfy
`moment a b (m + 1) = (m + a) / b * moment a b m - (m : ℝ) / b * endpointMass a b`. -/
public theorem moment_succ {a b : ℝ} (ha : 0 < a) (hab : a < b) (m : ℕ) :
    moment a b (m + 1) = (m + a) / b * moment a b m - (m : ℝ) / b * endpointMass a b := by
  have hb := ha.trans hab
  simp only [moment, continuousMoment_succ ha hb]
  have h := endpointMass_balance ha hab
  calc
    _ = (a + m) / b * ((1 - endpointMass a b) * continuousMoment a b m) + endpointMass a b -
        (((1 - endpointMass a b) * (Real.exp (-b) * b ^ a) / lowerGamma a b) / b) := by ring
    _ = _ := by
      rw [h]
      field_simp [hb.ne']
      ring

/-- For `0 < a` and `a < b`, the mean `moment a b 1` is `a / b`. -/
public theorem moment_one {a b : ℝ} (ha : 0 < a) (hab : a < b) : moment a b 1 = a / b := by
  simpa [moment_zero ha (ha.trans hab)] using moment_succ ha hab 0

end ProbabilityTheory.SaturatedGammaMixture
