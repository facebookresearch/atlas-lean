/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.Basic
public import Physlib.StatisticalMechanics.BoltzmannConstant

/-!
# Einstein's 1905 light-quanta argument

The zero-normalized Wien entropy integral and the full-transfer photoelectric model.

## i. Overview

The entropy integral and volume/weight identities are global analytic-model results on their
stated domains. Their physical radiation interpretation additionally assumes the low-density
regime in which Wien's approximation applies, as Einstein qualifies in §§4 and 6.
For a positive-temperature state satisfying the postulated Wien equality, necessarily
`0 < ρ = E / (V * δ) < α * ν ^ 3`. Equality gives zero analytic inverse temperature;
larger density gives a negative value. This inequality alone does not certify Wien accuracy.
A physical volume comparison presumes the applicable regime at both endpoint states.

Write `kB = R/N` and `h = kB * β` to translate the historical constants. Physical interpretation
uses a consistent system of units, but the scalar functions do not enforce dimensions.
The parameter `h` is a positive real scalar; `kB` uses `BoltzmannConstant`.
Tests of Physlib Planck-constant compatibility are representation checks, not SI calibration.
The finite bandwidth is retained. The independent-quanta analogy is conditional on the physical
Wien regime; no photon probability space or microscopic ensemble is constructed.

The photoelectric conclusions concern the maximal surface-electron energy under the explicit
postulate that one quantum transfers its entire energy to one electron. They do not establish
intensity independence, fluorescence, or the partial-transfer alternative.

## ii. Key results

* `wienEntropyDensity_eq`: integration of the inverted Wien law
* `wien_entropy_volume_change`: the fixed-energy entropy change
* `boltzmann_weight`: the relative statistical weight from Boltzmann's relation
* `photoelectric_threshold`: existence of nonnegative kinetic energy
* `existsUnique_stoppingPotential`: the nonnegative stopping voltage

## iii. Table of contents

* A. Wien inversion and zero-normalized entropy
* B. Band energy and volume dependence
* C. Boltzmann relative weight
* D. Full-transfer photoelectric model

## iv. References

* A. Einstein, "Über einen die Erzeugung und Verwandlung des Lichtes betreffenden
  heuristischen Gesichtspunkt", Annalen der Physik 17 (1905), 132-148,
  §§3-6 and §8, https://doi.org/10.1002/andp.19053220607
-/

@[expose] public section

namespace EinsteinLightQuanta

open Real

/-! ## A. Wien inversion and zero-normalized entropy -/

/-- Analytic integral model inspired by inversion of Wien's limiting law, defined for real density.
Its radiation interpretation presumes positive temperature and the applicable low-density
Wien approximation. Positive temperature requires `ρ < α * ν ^ 3`, not just `ρ > 0`.
The zero-density endpoint fixes the model normalization and uses an integrable representative;
it is not a positive-temperature state. Other extended values have no asserted physical meaning. -/
noncomputable def wienEntropyDensity (kB : BoltzmannConstant)
    (h α ν : {x : ℝ // 0 < x}) (ρ : ℝ) : ℝ :=
  ∫ x in 0..ρ, -((kB : ℝ) / ((h : ℝ) * ν)) * log (x / ((α : ℝ) * (ν : ℝ) ^ 3))

/-- Zero-density normalization of the analytic model, motivated by Einstein's §3.
This endpoint identity does not assert a positive-temperature radiation state. -/
@[simp] lemma wienEntropyDensity_zero (kB : BoltzmannConstant)
    (h α ν : {x : ℝ // 0 < x}) : wienEntropyDensity kB h α ν 0 = 0 := by
  simp [wienEntropyDensity]

/-- Integrability of the analytic model despite its singular zero-density endpoint.
This mathematical fact is independent of the physical accuracy of Wien's approximation. -/
lemma intervalIntegrable_wienInverseTemperature (kB : BoltzmannConstant)
    (h α ν ρ : {x : ℝ // 0 < x}) :
    IntervalIntegrable
      (fun x => -((kB : ℝ) / ((h : ℝ) * ν)) *
        log (x / ((α : ℝ) * (ν : ℝ) ^ 3))) MeasureTheory.volume 0 (ρ : ℝ) := by
  let A := (α : ℝ) * (ν : ℝ) ^ 3
  have ha : A ≠ 0 := ne_of_gt (mul_pos α.property (pow_pos ν.property 3))
  have hl := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := (ρ : ℝ) / A)).comp_mul_right
    (c := A⁻¹)
  have hlog : IntervalIntegrable (fun x => log (x / A)) MeasureTheory.volume 0 (ρ : ℝ) := by
    simpa only [div_inv_eq_mul, zero_mul, inv_inv, div_mul_cancel₀ _ ha,
      div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ ha, mul_one] using hl
  exact hlog.const_mul _

/-- Closed form of the analytic entropy-density model, from integrating the inverted formula.
Its interpretation as radiation entropy in §4 additionally presumes the low-density Wien regime;
positivity of the parameters alone does not provide that physical premise. -/
lemma wienEntropyDensity_eq (kB : BoltzmannConstant)
    (h α ν ρ : {x : ℝ // 0 < x}) :
    wienEntropyDensity kB h α ν ρ =
      -((kB : ℝ) * ρ / ((h : ℝ) * ν)) *
        (log ((ρ : ℝ) / ((α : ℝ) * (ν : ℝ) ^ 3)) - 1) := by
  have ha : (α : ℝ) * (ν : ℝ) ^ 3 ≠ 0 :=
    ne_of_gt (mul_pos α.property (pow_pos ν.property 3))
  unfold wienEntropyDensity
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div log ha]
  simp only [zero_div, smul_eq_mul, integral_log_from_zero]
  field_simp [ne_of_gt h.property, ne_of_gt α.property, ne_of_gt ν.property]

/-- Conditional inversion of the postulated Wien equality at positive density and temperature.
The equality is model input; this lemma does not establish physical approximation accuracy. -/
lemma wien_inverse_temperature (kB : BoltzmannConstant)
    (h α ν T ρ : {x : ℝ // 0 < x})
    (hWien : (ρ : ℝ) = (α : ℝ) * (ν : ℝ) ^ 3 *
      exp (-((h : ℝ) * ν) / ((kB : ℝ) * T))) :
    1 / (T : ℝ) = -((kB : ℝ) / ((h : ℝ) * ν)) *
      log ((ρ : ℝ) / ((α : ℝ) * (ν : ℝ) ^ 3)) := by
  have ha : (α : ℝ) * (ν : ℝ) ^ 3 ≠ 0 :=
    ne_of_gt (mul_pos α.property (pow_pos ν.property 3))
  rw [hWien, mul_div_cancel_left₀ _ ha, log_exp]
  field_simp [ne_of_gt h.property, ne_of_gt ν.property,
    ne_of_gt T.property, kB.val_ne_zero]

/-- Positive temperature and the postulated Wien equality force density below the prefactor.
This is a necessary model condition, not a sufficient criterion for physical Wien accuracy. -/
lemma wien_density_lt_prefactor (kB : BoltzmannConstant)
    (h α ν T ρ : {x : ℝ // 0 < x})
    (hWien : (ρ : ℝ) = (α : ℝ) * (ν : ℝ) ^ 3 *
      exp (-((h : ℝ) * ν) / ((kB : ℝ) * T))) :
    (ρ : ℝ) < (α : ℝ) * (ν : ℝ) ^ 3 := by
  have ha : 0 < (α : ℝ) * (ν : ℝ) ^ 3 := mul_pos α.property (pow_pos ν.property 3)
  have he : -((h : ℝ) * ν) / ((kB : ℝ) * T) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos h.property ν.property))
      (mul_pos kB.pos T.property)
  rw [hWien]
  simpa only [mul_one] using mul_lt_mul_of_pos_left (exp_lt_one_iff.mpr he) ha

/-- Derivative of the analytic integral model at every positive density, excluding zero.
It represents physical inverse temperature only for positive-temperature states satisfying the
postulated Wien equality in the applicable low-density approximation regime. -/
lemma hasDerivAt_wienEntropyDensity (kB : BoltzmannConstant)
    (h α ν ρ : {x : ℝ // 0 < x}) :
    HasDerivAt (wienEntropyDensity kB h α ν)
      (-((kB : ℝ) / ((h : ℝ) * ν)) *
        log ((ρ : ℝ) / ((α : ℝ) * (ν : ℝ) ^ 3))) ρ := by
  let C := (kB : ℝ) / ((h : ℝ) * ν)
  let A := (α : ℝ) * (ν : ℝ) ^ 3
  have ha : A ≠ 0 := ne_of_gt (mul_pos α.property (pow_pos ν.property 3))
  have hd := ((hasDerivAt_id (ρ : ℝ)).const_mul (-C)).mul
    ((((hasDerivAt_id (ρ : ℝ)).div_const A).log
      (div_ne_zero (ne_of_gt ρ.property) ha)).sub_const 1)
  have heq : wienEntropyDensity kB h α ν =ᶠ[nhds (ρ : ℝ)]
      (fun x => -C * x * (log (x / A) - 1)) := by
    filter_upwards [eventually_gt_nhds ρ.property] with x hx
    simpa only [C, A, div_eq_mul_inv, neg_mul, mul_neg, mul_assoc, mul_left_comm, mul_comm] using
      wienEntropyDensity_eq kB h α ν ⟨x, hx⟩
  convert hd.congr_of_eventuallyEq heq using 1
  dsimp [C, A]
  field_simp [ne_of_gt ρ.property, ne_of_gt h.property,
    ne_of_gt α.property, ne_of_gt ν.property]
  ring

/-! ## B. Band energy and volume dependence -/

/-- Analytic band-entropy model with `E = V * ρ * δ`, extended to all positive parameters.
The fixed positive bandwidth `δ` represents Einstein's `dν`. Radiation interpretation additionally
presumes a narrow band and the applicable low-density Wien regime; for positive temperature
`E / (V * δ) < α * ν ^ 3` is necessary, but not sufficient for approximation accuracy. -/
noncomputable def wienEntropy (kB : BoltzmannConstant)
    (h α ν δ E V : {x : ℝ // 0 < x}) : ℝ :=
  (V : ℝ) * δ * wienEntropyDensity kB h α ν ((E : ℝ) / ((V : ℝ) * δ))

/-- Closed form of the analytic band-entropy model, obtained from the density integral.
The physical §4 interpretation remains restricted to radiation in the low-density Wien regime. -/
lemma wienEntropy_eq (kB : BoltzmannConstant)
    (h α ν δ E V : {x : ℝ // 0 < x}) :
    wienEntropy kB h α ν δ E V =
      -((kB : ℝ) * E / ((h : ℝ) * ν)) *
        (log ((E : ℝ) / ((V : ℝ) * ((δ : ℝ) * ((α : ℝ) * (ν : ℝ) ^ 3)))) - 1) := by
  unfold wienEntropy
  rw [wienEntropyDensity_eq kB h α ν
    ⟨(E : ℝ) / ((V : ℝ) * δ), div_pos E.property (mul_pos V.property δ.property)⟩]
  simp only [div_div, mul_assoc]
  field_simp [ne_of_gt h.property, ne_of_gt ν.property,
    ne_of_gt V.property, ne_of_gt δ.property]

/-- Global volume identity of the analytic model at fixed energy, frequency and bandwidth.
It is derived from the integral. Interpreting both sides as physical radiation entropies in §4
additionally presumes positive-temperature states in the applicable low-density Wien regime
at both volumes; positive inputs alone do not establish this premise. -/
theorem wien_entropy_volume_change (kB : BoltzmannConstant)
    (h α ν δ E V V₀ : {x : ℝ // 0 < x}) :
    wienEntropy kB h α ν δ E V - wienEntropy kB h α ν δ E V₀ =
      ((kB : ℝ) * E / ((h : ℝ) * ν)) * log ((V : ℝ) / V₀) := by
  have ha : (δ : ℝ) * ((α : ℝ) * (ν : ℝ) ^ 3) ≠ 0 :=
    ne_of_gt (mul_pos δ.property (mul_pos α.property (pow_pos ν.property 3)))
  rw [wienEntropy_eq, wienEntropy_eq,
    log_div (ne_of_gt E.property) (mul_ne_zero (ne_of_gt V.property) ha),
    log_div (ne_of_gt E.property) (mul_ne_zero (ne_of_gt V₀.property) ha),
    log_mul (ne_of_gt V.property) ha, log_mul (ne_of_gt V₀.property) ha,
    log_div (ne_of_gt V.property) (ne_of_gt V₀.property)]
  ring

/-! ## C. Boltzmann relative weight -/

/-- Analytic-model entropy and an explicit Boltzmann relation give the volume power law.
The radiation analogy with independent quanta in §6 additionally presumes the applicable
low-density Wien regime at both states. The lemma proves no physical approximation accuracy
and constructs no probability space. -/
theorem boltzmann_weight (kB : BoltzmannConstant)
    (h α ν δ E V V₀ W : {x : ℝ // 0 < x})
    (hBoltzmann : wienEntropy kB h α ν δ E V - wienEntropy kB h α ν δ E V₀ =
      (kB : ℝ) * log (W : ℝ)) :
    (W : ℝ) = ((V : ℝ) / V₀) ^ ((E : ℝ) / ((h : ℝ) * ν)) := by
  have hv : 0 < (V : ℝ) / V₀ := div_pos V.property V₀.property
  apply log_injOn_pos W.property (rpow_pos_of_pos hv _)
  rw [log_rpow hv]
  apply mul_left_cancel₀ kB.val_ne_zero
  rw [← hBoltzmann, wien_entropy_volume_change]
  ring

/-- Unique positive relative weight for Boltzmann's relation in the global analytic model.
This non-vacuous model witness does not establish the physical Wien regime needed for
its interpretation as a radiation weight. -/
lemma existsUnique_boltzmann_weight (kB : BoltzmannConstant)
    (h α ν δ E V V₀ : {x : ℝ // 0 < x}) :
    ∃! W : {x : ℝ // 0 < x},
      wienEntropy kB h α ν δ E V - wienEntropy kB h α ν δ E V₀ =
        (kB : ℝ) * log (W : ℝ) := by
  have hv : 0 < (V : ℝ) / V₀ := div_pos V.property V₀.property
  refine ⟨⟨((V : ℝ) / V₀) ^ ((E : ℝ) / ((h : ℝ) * ν)),
    rpow_pos_of_pos hv _⟩, ?_, ?_⟩
  · dsimp only
    rw [wien_entropy_volume_change, log_rpow hv]
    ring
  · intro W hW
    apply Subtype.ext
    exact boltzmann_weight kB h α ν δ E V V₀ W hW

/-- For a subvolume, the analytic-model relative weight lies in `(0, 1]`.
The bound alone is not physical Wien validity or a probability-space construction. The §6
radiation confinement interpretation additionally assumes the low-density Wien regime. -/
lemma boltzmann_weight_bounds (kB : BoltzmannConstant)
    (h α ν δ E V V₀ W : {x : ℝ // 0 < x})
    (hBoltzmann : wienEntropy kB h α ν δ E V - wienEntropy kB h α ν δ E V₀ =
      (kB : ℝ) * log (W : ℝ)) (hV : (V : ℝ) ≤ V₀) :
    0 < (W : ℝ) ∧ (W : ℝ) ≤ 1 := by
  refine ⟨W.property, ?_⟩
  rw [boltzmann_weight kB h α ν δ E V V₀ W hBoltzmann]
  exact rpow_le_one (div_pos V.property V₀.property).le
    ((div_le_one V₀.property).mpr hV) (div_pos E.property (mul_pos h.property ν.property)).le

/-- With the assumed integer-energy relation, the analytic weight matches the §5 power law.
The §6 radiation analogy remains conditional on the physical low-density Wien regime.
This algebraic comparison neither derives quantization nor constructs independent particles. -/
lemma boltzmann_weight_of_integer_quanta (kB : BoltzmannConstant)
    (h α ν δ E V V₀ W : {x : ℝ // 0 < x}) (n : ℕ)
    (hEnergy : (E : ℝ) = (n : ℝ) * ((h : ℝ) * ν))
    (hBoltzmann : wienEntropy kB h α ν δ E V - wienEntropy kB h α ν δ E V₀ =
      (kB : ℝ) * log (W : ℝ)) :
    (W : ℝ) = ((V : ℝ) / V₀) ^ n := by
  rw [boltzmann_weight kB h α ν δ E V V₀ W hBoltzmann, hEnergy,
    mul_div_cancel_right₀ _ (mul_ne_zero (ne_of_gt h.property) (ne_of_gt ν.property)),
    rpow_natCast]

/-! ## D. Full-transfer photoelectric model

These are algebraic consequences of a separate full-transfer postulate. The global analytic
entropy identities do not justify that postulate for arbitrary physical radiation.
-/

/-- In the full-transfer surface-electron model (§8), the energy balance admits
nonnegative kinetic energy exactly at or above the threshold frequency.
This is energetic feasibility, not a claim about an electron emission rate. -/
theorem photoelectric_threshold (h ν : {x : ℝ // 0 < x}) (work : NNReal) :
    (∃ K : ℝ, 0 ≤ K ∧ (h : ℝ) * ν = K + work) ↔
      (work : ℝ) / (h : ℝ) ≤ ν := by
  rw [div_le_iff₀ h.property]
  constructor
  · rintro ⟨K, hK, hEnergy⟩
    nlinarith
  · intro hThreshold
    refine ⟨(h : ℝ) * ν - work, ?_, by ring⟩
    exact sub_nonneg.mpr (by simpa [mul_comm] using hThreshold)

/-- The postulated full-transfer balance has no nonnegative kinetic energy below threshold.
This is a statement about the algebraic model, not an unconditional radiation-emission law. -/
lemma photoelectric_subthreshold (h ν : {x : ℝ // 0 < x}) (work : NNReal)
    (hSubthreshold : (ν : ℝ) < (work : ℝ) / (h : ℝ)) :
    ¬ ∃ K : ℝ, 0 ≤ K ∧ (h : ℝ) * ν = K + work := by
  rw [photoelectric_threshold]
  exact not_le_of_gt hSubthreshold

/-- In the full-transfer model, at or above threshold there is a unique nonnegative stopping
potential, with positive charge magnitude `e` and `e * U = h * ν - work` (§8). -/
theorem existsUnique_stoppingPotential (h ν e : {x : ℝ // 0 < x}) (work : NNReal)
    (hThreshold : (work : ℝ) / (h : ℝ) ≤ ν) :
    ∃! U : ℝ, 0 ≤ U ∧ (e : ℝ) * U = (h : ℝ) * ν - work := by
  have hK : 0 ≤ (h : ℝ) * ν - work :=
    sub_nonneg.mpr (by simpa [mul_comm] using (div_le_iff₀ h.property).mp hThreshold)
  refine ⟨((h : ℝ) * ν - work) / (e : ℝ), ⟨div_nonneg hK e.property.le, ?_⟩, ?_⟩
  · exact mul_div_cancel₀ _ (ne_of_gt e.property)
  · intro U hU
    apply (eq_div_iff (ne_of_gt e.property)).mpr
    simpa [mul_comm] using hU.2

/-- Two voltages satisfying the postulated full-transfer balances obey the §8 affine
frequency law, with slope `h / e`; the material work cancels. -/
lemma stoppingPotential_slope (h ν₁ ν₂ e : {x : ℝ // 0 < x})
    (work U₁ U₂ : NNReal)
    (hU₁ : (e : ℝ) * U₁ = (h : ℝ) * ν₁ - work)
    (hU₂ : (e : ℝ) * U₂ = (h : ℝ) * ν₂ - work) :
    (U₂ : ℝ) - U₁ = ((h : ℝ) / e) * ((ν₂ : ℝ) - ν₁) := by
  apply mul_left_cancel₀ (ne_of_gt e.property)
  calc
    (e : ℝ) * ((U₂ : ℝ) - U₁) = (h : ℝ) * ν₂ - (h : ℝ) * ν₁ := by
      rw [mul_sub, hU₂, hU₁]
      ring
    _ = (e : ℝ) * (((h : ℝ) / e) * ((ν₂ : ℝ) - ν₁)) := by
      field_simp [ne_of_gt e.property]

end EinsteinLightQuanta
