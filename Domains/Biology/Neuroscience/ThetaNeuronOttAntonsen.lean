/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.OttAntonsenDensity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theta neurons on a ring and their Ott–Antonsen field

Laing and Omel'chenko's finite ring and continuum equation use the same pulse. Multiplication by
`1 - cos θ` shifts a Fourier mode by one in each direction. This gives the entire pulse polynomial,
including its boundary values, without integrating a singular density at a synchronized state.
A Poisson integral identifies its values on the open disk with angular averages. The same integral
applied to the lifted phase velocity gives the local drift; evaluating its continuation in the
excitability at the upper Lorentzian pole gives the field. These identities do not assert a
finite-population convergence theorem.

## References

* C. R. Laing and O. E. Omel'chenko, *Periodic solutions in next generation neural field models*,
  Biological Cybernetics **117** (2023), 259–274, §1, https://doi.org/10.1007/s00422-023-00969-6.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.ThetaNeuronOttAntonsen

open Complex MeasureTheory Metric ProbabilityTheory
open scoped Real NNReal
open WantedExt.Biology.Neuroscience.OttAntonsenWanted (poissonDensity)
open Domains.Biology.Neuroscience.OttAntonsenDensity (poissonDensity_eq_div_norm_sq)

noncomputable section

/-- For a natural pulse exponent `n`, the unit-mean normalizing coefficient is
`aₙ = 2π / ∫₀²π (1 − cos θ)ⁿ dθ`. The case `n = 0` is the constant pulse.

Sources: Laing and Omel'chenko (2023), §1, normalization following Eq. (2). -/
def pulseScale (n : ℕ) : ℝ := 2 * π / ∫ θ in (0 : ℝ)..2 * π, (1 - Real.cos θ) ^ n

/-- The normalized synaptic pulse of natural exponent `n` at the real phase `θ` is
`aₙ (1 − cos θ)ⁿ`, with unit angular mean.

Sources: Laing and Omel'chenko (2023), §1, following Eq. (2). -/
def pulse (n : ℕ) (θ : ℝ) : ℝ := pulseScale n * (1 - Real.cos θ) ^ n

/-- For every natural `n`, the pulse has integral `2π` over one full turn.

Sources: Laing and Omel'chenko (2023), §1, normalization following Eq. (2). -/
theorem integral_pulse (n : ℕ) : (∫ θ in (0 : ℝ)..2 * π, pulse n θ) = 2 * π := by
  have h : 0 < ∫ θ in (0 : ℝ)..2 * π, (1 - Real.cos θ) ^ n := by
    apply intervalIntegral.integral_pos (by positivity) (by fun_prop)
    · exact fun x _ ↦ pow_nonneg (sub_nonneg.mpr (Real.cos_le_one x)) _
    · exact ⟨π, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, by simpa using
        pow_pos (by norm_num : 0 < (1 : ℝ) - -1) n⟩
  simp only [pulse, intervalIntegral.integral_const_mul, pulseScale, div_mul_cancel₀ _ h.ne']

/-- For real `A`, the ring coupling is the `2π`-periodic kernel `(1 + A cos x)/(2π)`.

Sources: Laing and Omel'chenko (2023), Eq. (3). -/
def cosineKernel (A : ℝ) : {K : ℝ → ℝ // Function.Periodic K (2 * π)} :=
  ⟨fun x ↦ (1 + A * Real.cos x) / (2 * π), fun x ↦ by rw [Real.cos_add_two_pi]⟩

/-- For a ring of `N` cells, real location `η₀` and positive half-width `γ`, the law of the
excitability vector is the product of `N` Cauchy laws with location `η₀` and scale `γ`.

Sources: Laing and Omel'chenko (2023), §1, Lorentzian density between Eqs. (2) and (3). -/
def excitabilityLaw (N : ℕ) (η₀ : ℝ) (γ : {r : ℝ // 0 < r}) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ ↦ cauchyMeasure η₀ ⟨γ.val, γ.property.le⟩

/-- For `N > 0` equally spaced cells, a `2π`-periodic kernel `K`, natural exponent `n`, real
phases `θ`, and cell `j`, the unscaled input is `(2π/N) ∑ₖ K(2π(j−k)/N) Pₙ(θₖ)`.

Sources: Laing and Omel'chenko (2023), Eq. (2) and the definition of `Kⱼₖ` before Eq. (3). -/
def ringInput {N : ℕ} (K : {f : ℝ → ℝ // Function.Periodic f (2 * π)}) (n : ℕ)
    (θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  (2 * π / N) * ∑ k, K.val (2 * π * ((j.val : ℝ) - k.val) / N) * pulse n (θ k)

/-- For a nonempty ring indexed by `Fin N`, with periodic kernel `K`, exponent `n`, real coupling
`κ`, and fixed excitabilities `η`, the time-dependent real phase lifts `θ` solve the network if
each `θⱼ` has derivative `1 − cos θⱼ + (1 + cos θⱼ)(ηⱼ + κ Iⱼ)` at every time.

Sources: Laing and Omel'chenko (2023), Eqs. (1)–(3). -/
def IsRingSolution {N : ℕ} (K : {f : ℝ → ℝ // Function.Periodic f (2 * π)}) (n : ℕ)
    (κ : ℝ) (η : Fin N → ℝ) (θ : ℝ → Fin N → ℝ) : Prop :=
  0 < N ∧ ∀ t j, HasDerivAt (fun s ↦ θ s j)
    (1 - Real.cos (θ t j) + (1 + Real.cos (θ t j)) * (η j + κ * ringInput K n (θ t) j)) t

/-- For a real angular density `ρ`, its local complex order parameter is the first moment
`∫₀²π ρ(θ) exp(iθ) dθ`. It is a phase average when `ρ` is a probability density.

Sources: Laing and Omel'chenko (2023), §1, interpretation of `z` after Eq. (5). -/
def localOrder (ρ : ℝ → ℝ) : ℂ := ∫ θ in (0 : ℝ)..2 * π, (ρ θ : ℂ) * exp (θ * I)

/-- At `‖z‖ < 1`, the order parameter of the Ott–Antonsen density centered at `z` is `z`.
The density's Fourier-coefficient convention uses `conj z` as its argument.

Sources: Laing and Omel'chenko (2023), §1 after Eq. (5); Ott and Antonsen (2008), Eqs. (7)–(8). -/
theorem localOrder_poissonDensity {z : ℂ} (hz : ‖z‖ < 1) :
    localOrder (poissonDensity ((starRingEnd ℂ) z)) = z := by
  simpa only [localOrder, conj_conj] using
    (Domains.Biology.Neuroscience.OttAntonsenDensity.poissonDensity_moments
      ((starRingEnd ℂ) z) (by simpa using hz)).2.2

-- The real part of this polynomial extends (1 − cos θ)ⁿ cos(kθ) harmonically.
private def mode : ℕ → ℤ → ℂ → ℂ
  | 0, k, z => z ^ k.natAbs
  | n + 1, k, z => mode n k z - (mode n (k + 1) z + mode n (k - 1) z) / 2

private theorem mode_diff (n : ℕ) (k : ℤ) : Differentiable ℂ (mode n k) := by
  induction n generalizing k with
  | zero => exact differentiable_id.pow _
  | succ n ih => exact (ih k).sub (((ih (k + 1)).add (ih (k - 1))).div_const 2)

private theorem mode_circle (n : ℕ) (k : ℤ) (θ : ℝ) :
    (mode n k (exp (θ * I))).re = (1 - Real.cos θ) ^ n * Real.cos (k * θ) := by
  induction n generalizing k with
  | zero =>
    have h (m : ℕ) : (exp (θ * I) ^ m).re = Real.cos ((m : ℝ) * θ) := by
      rw [← exp_nat_mul, ← mul_assoc, ← ofReal_natCast, ← ofReal_mul, exp_ofReal_mul_I_re]
    simp only [mode, h, pow_zero, one_mul]
    cases k <;> simp [Int.natAbs, Int.cast_negSucc, neg_mul]
  | succ n ih =>
    simp only [mode, sub_re, div_ofNat_re, add_re, ih, Int.cast_add, Int.cast_one, Int.cast_sub,
      add_mul, sub_mul, one_mul, Real.cos_add, Real.cos_sub, pow_succ]
    ring

/-- For natural `n`, `Hₙ(z)` is the real polynomial obtained by extending the normalized pulse
from the circle: replace each Fourier cosine `cos(kθ)` by `Re(z^|k|)`. The formula includes
fully synchronized boundary states, not just points admitting a Poisson density.

Sources: Laing and Omel'chenko (2023), §1, finite Fourier expansion following Eq. (5). -/
def meanPulse (n : ℕ) (z : ℂ) : ℝ := pulseScale n * (mode n 0 z).re

/-- For every exponent and real angle, the pulse polynomial at `z = exp(iθ)` is the pulse at
that phase, including at the firing phase `π`.

Sources: Laing and Omel'chenko (2023), §1 after Eqs. (2), (5); boundary identity derived here. -/
theorem meanPulse_on_circle (n : ℕ) (θ : ℝ) : meanPulse n (exp (θ * I)) = pulse n θ := by
  simp [meanPulse, mode_circle, pulse]

private theorem raw_poisson_average (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (∫ θ in (0 : ℝ)..2 * π,
      poissonDensity ((starRingEnd ℂ) z) θ * (1 - Real.cos θ) ^ n) = (mode n 0 z).re := by
  have hh : InnerProductSpace.HarmonicOnNhd (fun w ↦ (mode n 0 w).re)
      (closedBall (0 : ℂ) 1) := fun w _ ↦ ((mode_diff n 0).analyticAt w).harmonicAt_re
  have h := hh.circleAverage_poissonKernel_smul (mem_ball_zero_iff.mpr hz)
  have hc (θ : ℝ) : circleMap (0 : ℂ) 1 θ = exp (θ * I) := by simp [circleMap]
  rw [Real.circleAverage_def, ← intervalIntegral.integral_smul] at h
  simpa only [poissonDensity, conj_conj, Pi.smul_apply', smul_eq_mul, hc, mode_circle,
    Int.cast_zero, zero_mul, Real.cos_zero, mul_one, div_eq_inv_mul, mul_assoc] using h

/-- For any natural exponent and any `z` strictly inside the disk, the angular integral of `Pₙ`
against the unit-mass Poisson density with first moment `z` equals `Hₙ(z)`.

Sources: Laing and Omel'chenko (2023), §1, expression for `Hₙ` after Eq. (5). -/
theorem integral_pulse_poissonDensity (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (∫ θ in (0 : ℝ)..2 * π, poissonDensity ((starRingEnd ℂ) z) θ * pulse n θ) =
      meanPulse n z := by
  simp only [pulse, meanPulse, mul_left_comm (poissonDensity _ _) (pulseScale n),
    intervalIntegral.integral_const_mul, raw_poisson_average n hz]

private theorem scale_two : pulseScale 2 = 2 / 3 := by
  have h := raw_poisson_average 2 (z := 0) (by simp)
  have hd (θ : ℝ) : poissonDensity 0 θ = (2 * π)⁻¹ := by
    simp [poissonDensity_eq_div_norm_sq, one_div]
  simp only [map_zero, hd, intervalIntegral.integral_const_mul] at h
  norm_num [mode, div_ofNat_re, sub_re, add_re] at h
  unfold pulseScale
  have hp : 2 * π ≠ 0 := by positivity
  have h' : (∫ θ in (0 : ℝ)..2 * π, (1 - Real.cos θ) ^ 2) = 2 * π * (3 / 2) := by
    calc
      _ = (2 * π) * ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, (1 - Real.cos θ) ^ 2) := by
        rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul]
      _ = _ := by rw [h]; ring
  rw [h']
  field_simp
  <;> ring

/-- For every complex `z`, the quadratic pulse polynomial, viewed as a complex number, is
`(2/3)[3/2 − (z + conj z) + (z² + conj(z)²)/4]`.

Sources: Laing and Omel'chenko (2023), §1, explicit `n = 2` formula after Eq. (5). -/
theorem meanPulse_two (z : ℂ) : (meanPulse 2 z : ℂ) =
    (2 / 3 : ℂ) * (3 / 2 - (z + (starRingEnd ℂ) z) + (z ^ 2 + (starRingEnd ℂ) z ^ 2) / 4) := by
  apply Complex.ext <;>
    norm_num [meanPulse, scale_two, mode, sub_re, add_re, sub_im, add_im, div_ofNat_re,
      div_ofNat_im, mul_re, mul_im, pow_two] <;> ring

/-- For a periodic coupling kernel `K` and real spatial activity `u`, the ring convolution at
`x` is `∫₀²π K(x−y)u(y) dy` (no extra factor `1/(2π)`).

Sources: Laing and Omel'chenko (2023), Eq. (5). -/
def ringConvolution (K : {f : ℝ → ℝ // Function.Periodic f (2 * π)}) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..2 * π, K.val (x - y) * u y

/-- For real `η₀, κ`, positive Lorentzian half-width `γ`, natural pulse exponent `n`, a periodic
kernel `K`, and a spatial order profile `z`, the continuum drift at `x`, writing `a = z(x)` and
`J = (K ∗ Hₙ(z))(x)`, is `((iη₀−γ)(1+a)²−i(1−a)²)/2 + iκ(1+a)²J/2`.

Sources: Laing and Omel'chenko (2023), Eqs. (4)–(5). -/
def field (K : {f : ℝ → ℝ // Function.Periodic f (2 * π)}) (n : ℕ) (η₀ κ : ℝ)
    (γ : {r : ℝ // 0 < r}) (z : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((I * η₀ - γ.val) * (1 + z x) ^ 2 - I * (1 - z x) ^ 2) / 2 +
    I * κ / 2 * (1 + z x) ^ 2 * ringConvolution K (fun y ↦ meanPulse n (z y)) x

/-- For periodic `K`, natural `n`, real `η₀, κ`, positive `γ`, the order field `z(t,x)` is a
physical solution when each spatial profile is `2π`-periodic and disk-valued, and the time
derivative at every `t,x` is the nonlocal right-hand side of Eq. (4).

Sources: Laing and Omel'chenko (2023), Eqs. (4)–(5) and the closed-disk condition following them. -/
def IsFieldSolution (K : {f : ℝ → ℝ // Function.Periodic f (2 * π)}) (n : ℕ) (η₀ κ : ℝ)
    (γ : {r : ℝ // 0 < r}) (z : ℝ → ℝ → ℂ) : Prop :=
  ∀ t, Function.Periodic (z t) (2 * π) ∧ ∀ x, ‖z t x‖ ≤ 1 ∧
    HasDerivAt (fun s ↦ z s x) (field K n η₀ κ γ (z t) x) t

-- The holomorphic polynomial interpolating d(exp(iθ))/dt on the phase circle.
private def lifted (η z : ℂ) : ℂ := I / 2 * (η * (1 + z) ^ 2 - (1 - z) ^ 2)

private theorem lifted_circle (η : ℂ) (θ : ℝ) : lifted η (exp (θ * I)) =
    I * exp (θ * I) * (1 - (Real.cos θ : ℂ) + (1 + (Real.cos θ : ℂ)) * η) := by
  let e := exp (θ * I)
  have he : (starRingEnd ℂ) e * e = 1 := by simp [conj_mul', e, norm_exp_ofReal_mul_I]
  have hc : e + (starRingEnd ℂ) e = 2 * (Real.cos θ : ℂ) := by
    apply Complex.ext <;> simp [e, exp_ofReal_mul_I_re, two_mul]
  have h : e ^ 2 + 1 = 2 * (Real.cos θ : ℂ) * e := by
    rw [← hc, add_mul, he, pow_two]
  change lifted η e = _
  dsimp only [lifted]
  change I / 2 * (η * (1 + e) ^ 2 - (1 - e) ^ 2) = _
  fold e
  linear_combination (I * η / 2 - I / 2) * h

/-- On a nonempty finite ring solution, each phasor `exp(iθⱼ)` has the quadratic lifted
derivative `i[(ηⱼ+κIⱼ)(1+exp(iθⱼ))² − (1−exp(iθⱼ))²]/2` at every time.

Sources: Laing and Omel'chenko (2023), Eqs. (1)–(2); phasor identity derived here. -/
theorem ring_phasor_derivative {N : ℕ} {K : {f : ℝ → ℝ // Function.Periodic f (2 * π)}}
    {n : ℕ} {κ : ℝ} {η : Fin N → ℝ} {θ : ℝ → Fin N → ℝ} (hθ : IsRingSolution K n κ η θ)
    (t : ℝ) (j : Fin N) :
    let e := exp ((θ t j : ℂ) * I)
    HasDerivAt (fun s ↦ exp ((θ s j : ℂ) * I))
      (I / 2 * (((η j + κ * ringInput K n (θ t) j : ℝ) : ℂ) * (1 + e) ^ 2 - (1 - e) ^ 2)) t := by
  change HasDerivAt _ (lifted _ _) _
  rw [lifted_circle]
  convert ((hθ.2 t j).ofReal_comp.mul_const I).cexp using 1
  push_cast
  ring

/-- For a periodic kernel `K`, natural `n`, real `η₀,κ`, positive `γ` and `‖z(x)‖ < 1`,
averaging the lifted phase velocity at `x` against its Poisson density at the upper pole
`η₀+iγ` gives exactly the Ott–Antonsen field, with input `J = (K ∗ Hₙ(z))(x)`.
This is an identity on the ansatz, not convergence of finite rings to that ansatz.

Sources: Laing and Omel'chenko (2023), §1, Eqs. (1)–(5); angular integral derived here. -/
theorem poisson_average_drift (K : {f : ℝ → ℝ // Function.Periodic f (2 * π)})
    (n : ℕ) (η₀ κ : ℝ) (γ : {r : ℝ // 0 < r}) (z : ℝ → ℂ) (x : ℝ) (hz : ‖z x‖ < 1) :
    let a : ℂ := η₀ + (γ.val : ℂ) * I + κ * ringConvolution K (fun y ↦ meanPulse n (z y)) x
    (∫ θ in (0 : ℝ)..2 * π, (poissonDensity ((starRingEnd ℂ) (z x)) θ : ℂ) *
      (I * exp (θ * I) * (1 - (Real.cos θ : ℂ) + (1 + (Real.cos θ : ℂ)) * a))) =
      field K n η₀ κ γ z x := by
  intro a
  simp_rw [← lifted_circle]
  have hd : Differentiable ℂ (lifted a) := by unfold lifted; fun_prop
  have h := hd.diffContOnCl.circleAverage_poissonKernel_smul (mem_ball_zero_iff.mpr hz)
  have hc (θ : ℝ) : circleMap (0 : ℂ) 1 θ = exp (θ * I) := by simp [circleMap]
  rw [Real.circleAverage_def, ← intervalIntegral.integral_smul] at h
  have hav : (∫ θ in (0 : ℝ)..2 * π, (poissonDensity ((starRingEnd ℂ) (z x)) θ : ℂ) *
      lifted a (exp (θ * I))) = lifted a (z x) := by
    simpa only [poissonDensity, conj_conj, Pi.smul_apply', hc, div_eq_inv_mul,
      Complex.real_smul, ofReal_mul, mul_assoc] using h
  rw [hav]
  dsimp [lifted, field, a]
  linear_combination (γ.val : ℂ) * (1 + z x) ^ 2 / 2 * I_sq

/-- For `z ≠ −1`, the firing-rate and voltage coordinate is `W = (1−conj z)/(1+conj z)`.
Its real part divided by `π` gives the rate, and its imaginary part the voltage coordinate.
The rational expression uses Lean's total division; the value at `−1` has no physical meaning.

Sources: Laing and Omel'chenko (2023), §1 after Eq. (5). -/
def rateVoltage (z : ℂ) : ℂ := (1 - (starRingEnd ℂ) z) / (1 + (starRingEnd ℂ) z)

/-- At every complex `z`, the real and imaginary parts of the totalized coordinate are
`(1−|z|²)/|1+z|²` and `2 Im(z)/|1+z|²`. For the physical observables one excludes `z = −1`.

Sources: Laing and Omel'chenko (2023), §1 after Eq. (5); component formulas derived here. -/
theorem rateVoltage_components (z : ℂ) : (rateVoltage z).re = (1 - ‖z‖ ^ 2) / ‖1 + z‖ ^ 2 ∧
    (rateVoltage z).im = 2 * z.im / ‖1 + z‖ ^ 2 := by
  simp only [rateVoltage, Complex.div_re, Complex.div_im, ← normSq_eq_norm_sq, normSq_apply,
    add_re, sub_re, add_im, sub_im, conj_re, conj_im, one_re, one_im, zero_add, zero_sub]
  constructor <;> ring

/-- For `‖z‖ < 1`, flux through the firing phase is its velocity `2` times the local angular
Poisson density there. This equals `Re(W)/π`.

Sources: Laing and Omel'chenko (2023), §1 after Eq. (5), firing-rate interpretation. -/
theorem firing_flux {z : ℂ} (hz : ‖z‖ < 1) :
    2 * poissonDensity ((starRingEnd ℂ) z) π = (rateVoltage z).re / π ∧ 0 < (rateVoltage z).re := by
  have hn : 1 + z ≠ 0 := by
    intro h
    have : z = -1 := by linear_combination h
    simp [this] at hz
  rw [(rateVoltage_components z).1, poissonDensity_eq_div_norm_sq, exp_pi_mul_I, norm_conj]
  have he : 1 - (starRingEnd ℂ) z * -1 = (starRingEnd ℂ) (1 + z) := by simp
  rw [he, norm_conj]
  constructor
  · field_simp
  · exact div_pos (by nlinarith [norm_nonneg z]) (sq_pos_of_pos (norm_pos_iff.mpr hn))

end

end Domains.Biology.Neuroscience.ThetaNeuronOttAntonsen
