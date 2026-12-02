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

/-- For positive scalar values `kB`, `h`, `α`, `ν` and any real density `ρ`, put
`A = α * ν ^ 3` and `φ(r) = wienEntropyDensity kB h α ν r`. The analytic definition is
`φ(ρ) = ∫ x in 0..ρ, -(kB / (h * ν)) * Real.log (x / A)` with Lebesgue measure.
The integral is oriented: `φ(0) = 0`, and for `ρ < 0`, `φ(ρ) = -φ(|ρ|)`.
At `x = 0` the integrand is `0`, since `Real.log 0 = 0`; `Real.log` is even on real inputs.
These zero/negative-density values describe the analytic extension, with no physical claim.
Radiation interpretation presumes positive temperature and the applicable low-density Wien
approximation. Under the postulated Wien equality, positive temperature requires `0 < ρ < A`;
that inequality alone does not certify approximation accuracy. The zero-density normalization
is not a positive-temperature state of the postulated Wien model. -/
noncomputable def wienEntropyDensity (kB : BoltzmannConstant)
    (h α ν : {x : ℝ // 0 < x}) (ρ : ℝ) : ℝ :=
  ∫ x in 0..ρ, -((kB : ℝ) / ((h : ℝ) * ν)) * log (x / ((α : ℝ) * (ν : ℝ) ^ 3))

/-- For positive scalar values `kB`, `h`, `α`, `ν`, let `A = α * ν ^ 3` and define
`φ(r) = ∫ x in 0..r, -(kB / (h * ν)) * Real.log (x / A)` with Lebesgue measure,
the analytic function `wienEntropyDensity kB h α ν r`. Then `φ(0) = 0`.
This is the zero-density normalization motivated by Einstein's §3, not an assertion of a
positive-temperature radiation state. It neither requires nor certifies physical Wien accuracy. -/
@[simp] lemma wienEntropyDensity_zero (kB : BoltzmannConstant)
    (h α ν : {x : ℝ // 0 < x}) : wienEntropyDensity kB h α ν 0 = 0 := by
  simp [wienEntropyDensity]

/-- For positive scalar values `kB`, `h`, `α`, `ν`, `ρ`, set `A = α * ν ^ 3`.
The function `f(x) = -(kB / (h * ν)) * Real.log (x / A)` is interval-integrable with
respect to Lebesgue measure between `0` and `ρ`, despite its logarithmic singularity near zero.
Its assigned value at zero is `f(0) = 0` because `Real.log 0 = 0`.
This integrability is a mathematical model property, independent of physical Wien accuracy.
Interpreting the inverted formula as physical inverse temperature additionally presumes a
positive-temperature state in the applicable low-density Wien approximation regime. -/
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

/-- For positive scalar values `kB`, `h`, `α`, `ν`, `ρ`, put `A = α * ν ^ 3` and
`φ(r) = ∫ x in 0..r, -(kB / (h * ν)) * Real.log (x / A)` with Lebesgue measure,
the analytic function `wienEntropyDensity kB h α ν r`. Integration gives
`φ(ρ) = -(kB * ρ / (h * ν)) * (Real.log (ρ / A) - 1)`.
This identity holds on the stated positive-density analytic domain. Calling it radiation
entropy in §4 additionally assumes positive temperature and the applicable low-density Wien
approximation. The necessary model condition `ρ < A` alone does not certify physical accuracy. -/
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

/-- For positive scalar values `kB`, `h`, `α`, `ν`, `T`, `ρ`, put `A = α * ν ^ 3`.
Assume the explicit Wien model equality `ρ = A * Real.exp (-(h * ν) / (kB * T))`.
Then `1 / T = -(kB / (h * ν)) * Real.log (ρ / A)` (§4).
The exponential equality is a hypothesis, not an empirical conclusion. Its algebraic inversion
neither establishes the low-density regime nor certifies physical approximation accuracy;
physical radiation interpretation additionally assumes that the Wien approximation applies. -/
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

/-- For positive scalar values `kB`, `h`, `α`, `ν`, `T`, `ρ`, let `A = α * ν ^ 3`.
If `ρ = A * Real.exp (-(h * ν) / (kB * T))`, then `ρ < A`.
Both positive temperature and the explicit model equality are premises. This is a necessary
condition within the Wien model, not a sufficient criterion for physical approximation accuracy.
Interpreting the model as radiation still assumes the applicable low-density Wien regime. -/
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

/-- For positive scalar values `kB`, `h`, `α`, `ν`, `ρ`, set `A = α * ν ^ 3` and
`φ(r) = ∫ x in 0..r, -(kB / (h * ν)) * Real.log (x / A)` with Lebesgue measure,
the analytic function `wienEntropyDensity kB h α ν r`. It is differentiable at `ρ` with
`φ'(ρ) = -(kB / (h * ν)) * Real.log (ρ / A)`. The point `ρ = 0` is excluded.
This derivative represents physical `1 / T` only when `T > 0` satisfies the postulated equality
`ρ = A * Real.exp (-(h * ν) / (kB * T))` and the low-density Wien approximation applies.
The necessary condition `ρ < A` alone does not certify approximation accuracy. -/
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

/-- For positive scalar values `kB`, `h`, `α`, `ν`, `δ`, `E`, `V`, define
`A = α * ν ^ 3`, `ρ = E / (V * δ)` and
`φ(r) = ∫ x in 0..r, -(kB / (h * ν)) * Real.log (x / A)` with Lebesgue measure.
The analytic band-entropy definition is `wienEntropy kB h α ν δ E V = V * δ * φ(ρ)`;
it uses the band-energy relation `E = V * ρ * δ`. The fixed bandwidth `δ` represents `dν`.
The definition covers all these positive parameters. Physical radiation interpretation instead
assumes a narrow band and a positive-temperature state in the applicable low-density Wien regime.
The necessary condition `ρ < A` is not sufficient to certify approximation accuracy. -/
noncomputable def wienEntropy (kB : BoltzmannConstant)
    (h α ν δ E V : {x : ℝ // 0 < x}) : ℝ :=
  (V : ℝ) * δ * wienEntropyDensity kB h α ν ((E : ℝ) / ((V : ℝ) * δ))

/-- For positive scalar values `kB`, `h`, `α`, `ν`, `δ`, `E`, `V`, set `A = α * ν ^ 3`.
The analytic band entropy satisfies
`wienEntropy kB h α ν δ E V = -(kB * E / (h * ν)) * (Real.log (E / (V * δ * A)) - 1)`.
Here the density is `ρ = E / (V * δ)` and `δ` is the fixed positive bandwidth.
The formula follows from the normalized entropy-density integral. Its §4 radiation interpretation
requires a narrow band and positive temperature in the applicable low-density Wien regime.
The necessary inequality `ρ < A` alone does not certify physical approximation accuracy. -/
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

/-- For positive scalar values `kB`, `h`, `α`, `ν`, `δ`, `E`, `V`, `V₀`, keep `E`, `ν`, `δ`
fixed. Put `A = α * ν ^ 3` and define the analytic band entropy for positive `v` by
`S(v) = -(kB * E / (h * ν)) * (Real.log (E / (v * δ * A)) - 1)`;
this is `wienEntropy kB h α ν δ E v`. Then
`S(V) - S(V₀) = (kB * E / (h * ν)) * Real.log (V / V₀)` (§4).
This is a global analytic-model identity. Physical radiation comparison requires a narrow band
and positive-temperature states in the applicable low-density Wien regime at BOTH endpoints.
The necessary bounds `E / (V * δ) < A` and `E / (V₀ * δ) < A` alone do not certify accuracy. -/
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

/-- For positive scalar values `kB`, `h`, `α`, `ν`, `δ`, `E`, `V`, `V₀`, `W`, put
`A = α * ν ^ 3` and `S(v) = -(kB * E / (h * ν)) * (Real.log (E / (v * δ * A)) - 1)`
for positive `v`; this is the analytic function `wienEntropy kB h α ν δ E v`.
Assume the explicit Boltzmann relation `S(V) - S(V₀) = kB * Real.log W`. Then
`W = (V / V₀) ^ (E / (h * ν))`, where the power is `Real.rpow` (§§5-6).
No subvolume assumption is made, so `W` is a relative weight, not a constructed event probability.
The radiation analogy additionally assumes a narrow band and positive-temperature states in the
applicable low-density Wien regime at BOTH endpoints. The necessary bounds
`E / (V * δ) < A` and `E / (V₀ * δ) < A` alone do not certify approximation accuracy.
No microscopic independent-particle probability space is constructed. -/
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

/-- For positive scalar values `kB`, `h`, `α`, `ν`, `δ`, `E`, `V`, `V₀`, define
`A = α * ν ^ 3` and `S(v) = -(kB * E / (h * ν)) * (Real.log (E / (v * δ * A)) - 1)`
for positive `v`; this is `wienEntropy kB h α ν δ E v`.
There is exactly one real `W > 0` with `S(V) - S(V₀) = kB * Real.log W`, namely
`W = (V / V₀) ^ (E / (h * ν))` using `Real.rpow`.
This constructs a relative weight in the analytic model, not a physical probability space.
Physical interpretation of Boltzmann's relation and the radiation weight additionally assumes a
narrow band and positive-temperature states in the applicable low-density Wien regime at BOTH
endpoints. The necessary bounds `E / (V * δ) < A` and `E / (V₀ * δ) < A` do not certify accuracy. -/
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

/-- For positive scalar values `kB`, `h`, `α`, `ν`, `δ`, `E`, `V`, `V₀`, `W`, define
`A = α * ν ^ 3` and `S(v) = -(kB * E / (h * ν)) * (Real.log (E / (v * δ * A)) - 1)`
for positive `v`; this is `wienEntropy kB h α ν δ E v`.
Assume `S(V) - S(V₀) = kB * Real.log W` and the subvolume inequality `V ≤ V₀`.
Then `0 < W` and `W ≤ 1` in the analytic model.
The bound does not construct a probability space or establish physical Wien validity. Radiation
interpretation requires a narrow band and positive-temperature states in the applicable
low-density Wien regime at BOTH endpoints; the necessary density bounds
`E / (V * δ) < A` and `E / (V₀ * δ) < A` alone do not certify approximation accuracy. -/
lemma boltzmann_weight_bounds (kB : BoltzmannConstant)
    (h α ν δ E V V₀ W : {x : ℝ // 0 < x})
    (hBoltzmann : wienEntropy kB h α ν δ E V - wienEntropy kB h α ν δ E V₀ =
      (kB : ℝ) * log (W : ℝ)) (hV : (V : ℝ) ≤ V₀) :
    0 < (W : ℝ) ∧ (W : ℝ) ≤ 1 := by
  refine ⟨W.property, ?_⟩
  rw [boltzmann_weight kB h α ν δ E V V₀ W hBoltzmann]
  exact rpow_le_one (div_pos V.property V₀.property).le
    ((div_le_one V₀.property).mpr hV) (div_pos E.property (mul_pos h.property ν.property)).le

/-- For positive scalar values `kB`, `h`, `α`, `ν`, `δ`, `E`, `V`, `V₀`, `W` and `n : ℕ`, put
`A = α * ν ^ 3` and `S(v) = -(kB * E / (h * ν)) * (Real.log (E / (v * δ * A)) - 1)`
for positive `v`; this is `wienEntropy kB h α ν δ E v`.
Assume BOTH `E = (n : ℝ) * (h * ν)` and `S(V) - S(V₀) = kB * Real.log W`.
Then `W = (V / V₀) ^ n`, where this is the natural-number power, matching the §5 volume law.
The integer-energy equation is a hypothesis: the result does not derive quantization or
independent particles. The §6 radiation analogy additionally requires a narrow band and
positive-temperature states in the applicable low-density Wien regime at BOTH endpoints.
The necessary bounds `E / (V * δ) < A` and `E / (V₀ * δ) < A` alone do not certify accuracy. -/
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

/-- For `h > 0`, `ν > 0` and a work function `work ≥ 0`, the full-transfer energy model has
`(∃ K : ℝ, 0 ≤ K ∧ h * ν = K + work) ↔ work / h ≤ ν` (§8).
The model postulates that one quantum of energy `h * ν` transfers its entire energy to one
surface electron, whose maximal outgoing kinetic energy obeys that balance with the fixed work.
At or above threshold a feasible energy is `K = h * ν - work`.
This is energetic feasibility in the separate full-transfer model, not an emission-rate claim;
the analytic Wien entropy identities do not establish the physical transfer postulate. -/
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

/-- For `h > 0`, `ν > 0`, `work ≥ 0` and the strict inequality `ν < work / h`, there is
no real `K` satisfying BOTH `0 ≤ K` and the energy balance `h * ν = K + work`.
Here `work` is the fixed work function in the separate full-transfer surface-electron model:
one quantum is postulated to transfer all of its energy `h * ν` to one electron (§8).
This algebraic nonexistence is not an unconditional radiation-emission law, and no transfer
postulate is derived from the analytic Wien entropy model. -/
lemma photoelectric_subthreshold (h ν : {x : ℝ // 0 < x}) (work : NNReal)
    (hSubthreshold : (ν : ℝ) < (work : ℝ) / (h : ℝ)) :
    ¬ ∃ K : ℝ, 0 ≤ K ∧ (h : ℝ) * ν = K + work := by
  rw [photoelectric_threshold]
  exact not_le_of_gt hSubthreshold

/-- For `h > 0`, `ν > 0`, charge magnitude `e > 0`, work function `work ≥ 0` and
`work / h ≤ ν`, there is exactly one real `U` with `0 ≤ U` and
`e * U = h * ν - work`: it is `U = (h * ν - work) / e` (§8).
This is the separate full-transfer model, which postulates that a quantum of energy `h * ν`
transfers its entire energy to one surface electron with the stated characteristic work.
The positive `e` is a charge magnitude. The result is not an emission-rate assertion, and the
analytic Wien entropy identities do not establish this physical transfer postulate. -/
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

/-- For `h > 0`, `ν₁ > 0`, `ν₂ > 0`, `e > 0` and nonnegative `work`, `U₁`, `U₂`, assume
BOTH full-transfer balances `e * U₁ = h * ν₁ - work` and `e * U₂ = h * ν₂ - work`.
Then `U₂ - U₁ = (h / e) * (ν₂ - ν₁)` (§8), with the same fixed work function at both frequencies.
The equality is valid even when the frequencies coincide; it divides only by positive `e`.
The affine slope `h / e` is a consequence of the separate postulated full-transfer energy model,
not an unconditional radiation law or a derivation of that postulate from Wien entropy. -/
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
