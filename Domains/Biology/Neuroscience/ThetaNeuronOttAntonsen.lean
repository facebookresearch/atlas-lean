/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.OttAntonsenDensity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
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
    · refine ⟨π, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, ?_⟩
      simp
  simp only [pulse, intervalIntegral.integral_const_mul, pulseScale, div_mul_cancel₀ _ h.ne']

/-- For real `A`, the ring coupling is the `2π`-periodic kernel `(1 + A cos x)/(2π)`.

Sources: Laing and Omel'chenko (2023), Eq. (3). -/
def cosineKernel (A : ℝ) : {K : ℝ → ℝ // Function.Periodic K (2 * π)} :=
  ⟨fun x ↦ (1 + A * Real.cos x) / (2 * π), fun x ↦ by simp only [Real.cos_add_two_pi]⟩

/-- For a ring of `N` cells, real location `η₀` and positive half-width `γ`, the law of the
excitability vector is the product of `N` Cauchy laws with location `η₀` and scale `γ`.

Hypotheses:
* The Lorentzian half-width is strictly positive.

Sources: Laing and Omel'chenko (2023), §1, Lorentzian density between Eqs. (2) and (3). -/
def excitabilityLaw (N : ℕ) (η₀ : ℝ) (γ : {r : ℝ // 0 < r}) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ ↦ cauchyMeasure η₀ ⟨γ.val, γ.property.le⟩

/-- For `N > 0` equally spaced cells, a `2π`-periodic kernel `K`, natural exponent `n`, real
phases `θ`, and cell `j`, the unscaled input is `(2π/N) ∑ₖ K(2π(j−k)/N) Pₙ(θₖ)`.

Hypotheses:
* The kernel is `2π`-periodic.
* The distinguished cell `j : Fin N` entails `N > 0`.

Sources: Laing and Omel'chenko (2023), Eq. (2) and the definition of `Kⱼₖ` before Eq. (3). -/
def ringInput {N : ℕ} (K : {f : ℝ → ℝ // Function.Periodic f (2 * π)}) (n : ℕ)
    (θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  (2 * π / N) * ∑ k, K.val (2 * π * ((j.val : ℝ) - k.val) / N) * pulse n (θ k)

/-- For a nonempty ring indexed by `Fin N`, with periodic kernel `K`, exponent `n`, real coupling
`κ`, and fixed excitabilities `η`, the time-dependent real phase lifts `θ` solve the network if
each `θⱼ` has derivative `1 − cos θⱼ + (1 + cos θⱼ)(ηⱼ + κ Iⱼ)` at every time.

Hypotheses:
* The kernel is `2π`-periodic.

Sources: Laing and Omel'chenko (2023), Eqs. (1)–(3). -/
def IsRingSolution {N : ℕ} (K : {f : ℝ → ℝ // Function.Periodic f (2 * π)}) (n : ℕ)
    (κ : ℝ) (η : Fin N → ℝ) (θ : ℝ → Fin N → ℝ) : Prop :=
  0 < N ∧ ∀ t j, HasDerivAt (fun s ↦ θ s j)
    (1 - Real.cos (θ t j) + (1 + Real.cos (θ t j)) * (η j + κ * ringInput K n (θ t) j)) t

/-- Given `N` ring phases and a finite neighborhood `s`, the empirical local order parameter is
`|s|⁻¹ ∑ⱼ∈ₛ exp(iθⱼ)`. It is zero on the empty neighborhood by the finite-mean convention.

Sources: Laing and Omel'chenko (2023), §1 after Eq. (5), local average of the unit phasors. -/
def neighborhoodOrder {N : ℕ} (θ : Fin N → ℝ) (s : Finset (Fin N)) : ℂ :=
  s.expect fun j ↦ exp (θ j * I)

/-- For any finite neighborhood of any ring of `N` phases, its empirical order parameter has
norm at most one. This includes a fully synchronized neighborhood and the empty neighborhood.

Sources: Laing and Omel'chenko (2023), §1 after Eq. (5); finite bound derived here. -/
theorem norm_neighborhoodOrder_le_one {N : ℕ} (θ : Fin N → ℝ) (s : Finset (Fin N)) :
    ‖neighborhoodOrder θ s‖ ≤ 1 := by
  rw [neighborhoodOrder, Finset.expect_eq_sum_div_card, norm_div, norm_natCast]
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  simpa only [norm_exp_ofReal_mul_I, Finset.sum_const, nsmul_eq_mul, mul_one] using
    norm_sum_le s (fun j ↦ exp (θ j * I))

/-- For a real angular density `ρ`, its local complex order parameter is the first moment
`∫₀²π ρ(θ) exp(iθ) dθ`. It is a phase average when `ρ` is a probability density.

Sources: Laing and Omel'chenko (2023), §1, interpretation of `z` after Eq. (5). -/
def localOrder (ρ : ℝ → ℝ) : ℂ := ∫ θ in (0 : ℝ)..2 * π, (ρ θ : ℂ) * exp (θ * I)

/-- At `‖z‖ < 1`, the order parameter of the Ott–Antonsen density centered at `z` is `z`.
The density's Fourier-coefficient convention uses `conj z` as its argument.

Hypotheses:
* `‖z‖ < 1`.

Sources: Laing and Omel'chenko (2023), §1 after Eq. (5); Ott and Antonsen (2008), Eqs. (7)–(8). -/
theorem localOrder_poissonDensity {z : ℂ} (hz : ‖z‖ < 1) :
    localOrder (poissonDensity ((starRingEnd ℂ) z)) = z := by
  simpa only [localOrder, conj_conj] using
    (Domains.Biology.Neuroscience.OttAntonsenDensity.poissonDensity_moments
      ((starRingEnd ℂ) z) (by simpa using hz)).2.2

/-- For natural `n` and integer `k`, the holomorphic polynomial extending the cosine mode of the
pulse has base `z^|k|`; each step subtracts half the sum of the two adjacent modes. Its real
part at `exp(iθ)` is `(1−cos θ)ⁿ cos(kθ)`.

Sources: Laing and Omel'chenko (2023), Fourier expansion after Eq. (5); recurrence derived here. -/
def pulseMode : ℕ → ℤ → ℂ → ℂ
  | 0, k, z => z ^ k.natAbs
  | n + 1, k, z => pulseMode n k z - (pulseMode n (k + 1) z + pulseMode n (k - 1) z) / 2

private theorem mode_diff (n : ℕ) (k : ℤ) : Differentiable ℂ (pulseMode n k) := by
  induction n generalizing k with
  | zero => exact differentiable_id.pow _
  | succ n ih => exact (ih k).sub (((ih (k + 1)).add (ih (k - 1))).div_const 2)

private theorem mode_circle (n : ℕ) (k : ℤ) (θ : ℝ) :
    (pulseMode n k (exp (θ * I))).re = (1 - Real.cos θ) ^ n * Real.cos (k * θ) := by
  induction n generalizing k with
  | zero =>
    have h (m : ℕ) : (exp (θ * I) ^ m).re = Real.cos ((m : ℝ) * θ) := by
      rw [← exp_nat_mul, ← mul_assoc, ← ofReal_natCast, ← ofReal_mul, exp_ofReal_mul_I_re]
    simp only [pulseMode, h, pow_zero, one_mul]
    cases k with
    | ofNat m => simp [Int.natAbs]
    | negSucc m =>
      simp only [Int.natAbs_negSucc, Nat.cast_succ, Int.cast_negSucc]
      rw [neg_mul, Real.cos_neg]
  | succ n ih =>
    simp only [pulseMode, sub_re, div_ofNat_re, add_re, ih, Int.cast_add, Int.cast_one,
      Int.cast_sub, add_mul, sub_mul, one_mul, Real.cos_add, Real.cos_sub, pow_succ]
    ring

/-- For natural `n`, `Hₙ(z)` is the real polynomial obtained by extending the normalized pulse
from the circle: replace each Fourier cosine `cos(kθ)` by `Re(z^|k|)`. The formula includes
fully synchronized boundary states, not just points admitting a Poisson density.

Sources: Laing and Omel'chenko (2023), §1, finite Fourier expansion following Eq. (5). -/
def meanPulse (n : ℕ) (z : ℂ) : ℝ := pulseScale n * (pulseMode n 0 z).re

/-- For every exponent and real angle, the pulse polynomial at `z = exp(iθ)` is the pulse at
that phase, including at the firing phase `π`.

Sources: Laing and Omel'chenko (2023), §1 after Eqs. (2), (5); boundary identity derived here. -/
theorem meanPulse_on_circle (n : ℕ) (θ : ℝ) : meanPulse n (exp (θ * I)) = pulse n θ := by
  simp [meanPulse, mode_circle, pulse]

private theorem raw_poisson_average (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (∫ θ in (0 : ℝ)..2 * π,
      poissonDensity ((starRingEnd ℂ) z) θ * (1 - Real.cos θ) ^ n) = (pulseMode n 0 z).re := by
  have hh : InnerProductSpace.HarmonicOnNhd (fun w ↦ (pulseMode n 0 w).re)
      (closedBall (0 : ℂ) 1) := fun w _ ↦ ((mode_diff n 0).analyticAt w).harmonicAt_re
  have h := hh.circleAverage_poissonKernel_smul (mem_ball_zero_iff.mpr hz)
  have hc (θ : ℝ) : circleMap (0 : ℂ) 1 θ = exp (θ * I) := by simp [circleMap]
  rw [Real.circleAverage_def, ← intervalIntegral.integral_smul] at h
  simpa only [poissonDensity, conj_conj, Pi.smul_apply', smul_eq_mul, hc, mode_circle,
    Int.cast_zero, zero_mul, Real.cos_zero, mul_one, div_eq_inv_mul, mul_assoc] using h

/-- For any natural exponent and any `z` strictly inside the disk, the angular integral of `Pₙ`
against the unit-mass Poisson density with first moment `z` equals `Hₙ(z)`.

Hypotheses:
* `‖z‖ < 1`.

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
  have hm : (pulseMode 2 0 0).re = 3 / 2 := by
    norm_num [pulseMode, div_ofNat_re, sub_re, add_re]
  rw [hm] at h
  unfold pulseScale
  have hp : 2 * π ≠ 0 := by positivity
  have h' : (∫ θ in (0 : ℝ)..2 * π, (1 - Real.cos θ) ^ 2) = 2 * π * (3 / 2) := by
    calc
      _ = (2 * π) * ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, (1 - Real.cos θ) ^ 2) := by
        rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul]
      _ = _ := by rw [h]
  rw [h']
  field_simp

/-- For every complex `z`, the quadratic pulse polynomial, viewed as a complex number, is
`(2/3)[3/2 − (z + conj z) + (z² + conj(z)²)/4]`.

Sources: Laing and Omel'chenko (2023), §1, explicit `n = 2` formula after Eq. (5). -/
theorem meanPulse_two (z : ℂ) : (meanPulse 2 z : ℂ) =
    (2 / 3 : ℂ) * (3 / 2 - (z + (starRingEnd ℂ) z) + (z ^ 2 + (starRingEnd ℂ) z ^ 2) / 4) := by
  apply Complex.ext <;>
    norm_num [meanPulse, scale_two, pulseMode, sub_re, add_re, sub_im, add_im, div_ofNat_re,
      div_ofNat_im, mul_re, mul_im, pow_two] <;> ring

/-- For a periodic coupling kernel `K` and real spatial activity `u`, the ring convolution at
`x` is `∫₀²π K(x−y)u(y) dy` (no extra factor `1/(2π)`).

Hypotheses:
* The kernel is `2π`-periodic.

Sources: Laing and Omel'chenko (2023), Eq. (5). -/
def ringConvolution (K : {f : ℝ → ℝ // Function.Periodic f (2 * π)}) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..2 * π, K.val (x - y) * u y

/-- For real `η₀, κ`, positive Lorentzian half-width `γ`, natural pulse exponent `n`, a periodic
kernel `K`, and a spatial order profile `z`, the continuum drift at `x`, writing `a = z(x)` and
`J = (K ∗ Hₙ(z))(x)`, is `((iη₀−γ)(1+a)²−i(1−a)²)/2 + iκ(1+a)²J/2`.

Hypotheses:
* The kernel is `2π`-periodic.
* The Lorentzian half-width is strictly positive.

Sources: Laing and Omel'chenko (2023), Eqs. (4)–(5). -/
def field (K : {f : ℝ → ℝ // Function.Periodic f (2 * π)}) (n : ℕ) (η₀ κ : ℝ)
    (γ : {r : ℝ // 0 < r}) (z : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((I * η₀ - γ.val) * (1 + z x) ^ 2 - I * (1 - z x) ^ 2) / 2 +
    I * κ / 2 * (1 + z x) ^ 2 * ringConvolution K (fun y ↦ meanPulse n (z y)) x

/-- For periodic `K`, natural `n`, real `η₀, κ`, positive `γ`, the order field `z(t,x)` is a
physical solution when each spatial profile is `2π`-periodic and disk-valued, each convolution
integrand is integrable over one turn, and the time derivative at every `t,x` equals the
nonlocal drift.

Hypotheses:
* The kernel is `2π`-periodic.
* The Lorentzian half-width is strictly positive.

Sources: Laing and Omel'chenko (2023), Eqs. (4)–(5) and the closed-disk condition following them. -/
def IsFieldSolution (K : {f : ℝ → ℝ // Function.Periodic f (2 * π)}) (n : ℕ) (η₀ κ : ℝ)
    (γ : {r : ℝ // 0 < r}) (z : ℝ → ℝ → ℂ) : Prop :=
  ∀ t, Function.Periodic (z t) (2 * π) ∧ ∀ x, ‖z t x‖ ≤ 1 ∧
    IntervalIntegrable (fun y ↦ K.val (x - y) * meanPulse n (z t y)) volume 0 (2 * π) ∧
    HasDerivAt (fun s ↦ z s x) (field K n η₀ κ γ (z t) x) t

-- The holomorphic polynomial interpolating d(exp(iθ))/dt on the phase circle.
private def lifted (η z : ℂ) : ℂ := I / 2 * (η * (1 + z) ^ 2 - (1 - z) ^ 2)

private theorem lifted_circle (η : ℂ) (θ : ℝ) : lifted η (exp (θ * I)) =
    I * exp (θ * I) * (1 - (Real.cos θ : ℂ) + (1 + (Real.cos θ : ℂ)) * η) := by
  let e := exp (θ * I)
  have he : (starRingEnd ℂ) e * e = 1 := by simp [conj_mul', e, norm_exp_ofReal_mul_I]
  have hc : e + (starRingEnd ℂ) e = 2 * (Real.cos θ : ℂ) := by
    rw [Complex.add_conj, show e.re = Real.cos θ from exp_ofReal_mul_I_re θ,
      ofReal_mul, ofReal_ofNat]
  have h : e ^ 2 + 1 = 2 * (Real.cos θ : ℂ) * e := by
    rw [← hc, add_mul, he, pow_two]
  change I / 2 * (η * (1 + e) ^ 2 - (1 - e) ^ 2) =
    I * e * (1 - (Real.cos θ : ℂ) + (1 + (Real.cos θ : ℂ)) * η)
  linear_combination (I * η / 2 - I / 2) * h

/-- On a nonempty finite ring solution, each phasor `exp(iθⱼ)` has the quadratic lifted
derivative `i[(ηⱼ+κIⱼ)(1+exp(iθⱼ))² − (1−exp(iθⱼ))²]/2` at every time.

Hypotheses:
* The kernel is `2π`-periodic.
* The phases solve the nonempty finite ring system for the given excitabilities and coupling.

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

Hypotheses:
* The kernel is `2π`-periodic.
* The Lorentzian half-width is strictly positive.
* `‖z x‖ < 1` at the point of evaluation.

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

Hypotheses:
* `‖z‖ < 1`.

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

/-- For a solution of the periodic disk-valued field with integrable coupling, real `κ,η₀` and
positive `γ`, at any `(t,x)` with `z(t,x) ≠ −1`, the voltage coordinate has time derivative
`γ + i[η₀ + κ(K ∗ Hₙ)(x) − W²]` (the QIF Riccati equation).

Hypotheses:
* The kernel is `2π`-periodic.
* The Lorentzian half-width is strictly positive.
* `z` solves the disk-valued field equation with periodic profiles and integrable input.
* `z t x ≠ −1`.

Sources: Laing and Omel'chenko (2023), §1, Eqs. (4)–(5) and the coordinate `W`;
transformed equation derived here. -/
theorem rateVoltage_derivative {K : {f : ℝ → ℝ // Function.Periodic f (2 * π)}} {n : ℕ}
    {η₀ κ : ℝ} {γ : {r : ℝ // 0 < r}} {z : ℝ → ℝ → ℂ} (hs : IsFieldSolution K n η₀ κ γ z)
    (t x : ℝ) (hz : z t x ≠ -1) : HasDerivAt (fun s ↦ rateVoltage (z s x))
      (γ.val + I * (η₀ + κ * ringConvolution K (fun y ↦ meanPulse n (z t y)) x -
        rateVoltage (z t x) ^ 2)) t := by
  have hc : HasDerivAt (fun s ↦ (starRingEnd ℂ) (z s x))
      ((starRingEnd ℂ) (field K n η₀ κ γ (z t) x)) t :=
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ((hs t).2 x).2.2
  have hden : 1 + (starRingEnd ℂ) (z t x) ≠ 0 := by
    intro h
    have h' := congrArg (starRingEnd ℂ) h
    simp only [map_add, map_one, conj_conj, map_zero] at h'
    exact hz (by linear_combination h')
  apply ((hc.const_sub 1).fun_div (hc.const_add 1) hden).congr_deriv
  simp only [rateVoltage, field, map_add, map_div₀, map_sub, map_mul, map_pow, map_one,
    map_ofNat, conj_ofReal, conj_I]
  field_simp [hden]
  ring

private theorem phasor_voltage (v : ℝ) :
    exp (((2 * Real.arctan v : ℝ) : ℂ) * I) * (1 - v * I) = 1 + v * I := by
  have hs : Real.sin (Real.arctan v) = v * Real.cos (Real.arctan v) := by
    apply (div_eq_iff (Real.cos_arctan_pos v).ne').mp
    simpa only [← Real.tan_eq_sin_div_cos] using Real.tan_arctan v
  have hu := Real.sin_sq_add_cos_sq (Real.arctan v)
  rw [hs] at hu
  apply Complex.ext <;>
    simp only [mul_re, mul_im, sub_re, sub_im, add_re, add_im, one_re, one_im, I_re, I_im,
      ofReal_re, ofReal_im, mul_zero, zero_add, add_zero, sub_zero, zero_sub,
      mul_one, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_two_mul,
      Real.sin_two_mul, hs] <;> nlinarith

/-- For every finite real voltage `v`, complete synchronization at `θ = 2 arctan v` gives
`W = i v`, hence zero firing rate and exactly that voltage. The missing circle point is `−1`.

Sources: Laing and Omel'chenko (2023), §1 after Eq. (5); synchronized case derived here. -/
theorem rateVoltage_synchronized (v : ℝ) :
    rateVoltage (exp (((2 * Real.arctan v : ℝ) : ℂ) * I)) = v * I := by
  let e := exp (((2 * Real.arctan v : ℝ) : ℂ) * I)
  let q : ℂ := v * I
  have hc := congrArg (starRingEnd ℂ) (phasor_voltage v)
  change (starRingEnd ℂ) (e * (1 - q)) = (starRingEnd ℂ) (1 + q) at hc
  have hq : (starRingEnd ℂ) q = -q := by simp [q]
  simp only [map_mul, map_sub, map_one, map_add, hq, sub_neg_eq_add] at hc
  have hden : 1 + (starRingEnd ℂ) e ≠ 0 := by
    intro h
    have ht : (2 : ℂ) = 0 := by linear_combination (1 + q) * h - hc
    exact two_ne_zero ht
  apply (div_eq_iff hden).mpr
  linear_combination -hc

/-- For the QIF coordinate `v = tan(θ/2)`, the angular density at `θ = 2 arctan v` times the
Jacobian `2/(1+v²)` gives the voltage density when `‖z‖ < 1`.

Sources: Laing and Omel'chenko (2023), §1 after Eq. (5); change of coordinates derived here. -/
def voltageDensity (z : ℂ) (v : ℝ) : ℝ :=
  poissonDensity ((starRingEnd ℂ) z) (2 * Real.arctan v) * (2 / (1 + v ^ 2))

/-- For `‖z‖ < 1`, the voltage density is Lorentzian with location `Im W` and positive width
`Re W`, where `W = (1−conj z)/(1+conj z)`. This is a density identity for every real voltage.

Hypotheses:
* `‖z‖ < 1`.

Sources: Laing and Omel'chenko (2023), §1 after Eq. (5); density identity derived here. -/
theorem voltageDensity_eq_cauchy {z : ℂ} (hz : ‖z‖ < 1) (v : ℝ) :
    voltageDensity z v = cauchyPDFReal (rateVoltage z).im
      ⟨(rateVoltage z).re, (firing_flux hz).2.le⟩ v := by
  let W := rateVoltage z
  let U := (starRingEnd ℂ) W
  let q : ℂ := v * I
  let e := exp (((2 * Real.arctan v : ℝ) : ℂ) * I)
  have he : e * (1 - q) = 1 + q := phasor_voltage v
  have hq : 1 - q ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [q] at this
  have hz' : 1 + z ≠ 0 := by
    intro h
    have : z = -1 := by linear_combination h
    simp [this] at hz
  have hU : U * (1 + z) = 1 - z := by
    simp only [U, W, rateVoltage, map_div₀, map_sub, map_add, map_one, conj_conj,
      div_mul_cancel₀ _ hz']
  have hUq : U + q ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    apply (firing_flux hz).2.ne'
    simpa [U, q, W] using h'
  have hnum : (e + z) * (1 - q) = (1 + q * U) * (1 + z) := by
    linear_combination he - q * hU
  have hden : (e - z) * (1 - q) = (U + q) * (1 + z) := by
    linear_combination he - hU
  have hfrac : (e + z) / (e - z) = q + ((1 + v ^ 2 : ℝ) : ℂ) / (U + q) := by
    calc
      _ = ((e + z) * (1 - q)) / ((e - z) * (1 - q)) := (mul_div_mul_right _ _ hq).symm
      _ = (1 + q * U) / (U + q) := by rw [hnum, hden, mul_div_mul_right _ _ hz']
      _ = _ := by
        field_simp [hUq]
        dsimp [q]
        push_cast
        linear_combination -(v : ℂ) ^ 2 * I_sq
  have hr : ((e + z) / (e - z)).re =
      (1 + v ^ 2) * W.re / ((v - W.im) ^ 2 + W.re ^ 2) := by
    rw [hfrac]
    simp only [q, U, add_re, mul_I_re, ofReal_im, neg_zero, zero_add, Complex.div_re,
      ofReal_re, conj_re, mul_I_im, add_im, conj_im, normSq_apply, zero_mul, zero_div, add_zero]
    ring
  calc
    voltageDensity z v = ((e + z) / (e - z)).re / (2 * π) * (2 / (1 + v ^ 2)) := by
      simp only [voltageDensity, poissonDensity, conj_conj, poissonKernel_eq_re_herglotzRieszKernel,
        Function.comp_apply, herglotzRieszKernel_def, sub_zero, e]
    _ = π⁻¹ * W.re * ((v - W.im) ^ 2 + W.re ^ 2)⁻¹ := by
      rw [hr]
      field_simp [show 1 + v ^ 2 ≠ 0 by positivity]
    _ = _ := rfl

-- The centered part of v times a Cauchy density has a logarithmic primitive. At symmetric
-- endpoints the difference of logarithms tends to zero, even for a nonzero location.
private theorem cauchy_pv (b : ℝ) (a : ℝ≥0) (ha : 0 < a) :
    Filter.Tendsto (fun R : ℝ ↦ ∫ v in -R..R, v * cauchyPDFReal b a v)
      Filter.atTop (nhds b) := by
  let D := fun v : ℝ ↦ (v - b) ^ 2 + (a : ℝ) ^ 2
  have ha' : 0 < (a : ℝ) := ha
  have hD (v : ℝ) : 0 < D v := by dsimp [D]; positivity
  let L := fun v : ℝ ↦ (a : ℝ) / (2 * π) * Real.log (D v)
  have hL (v : ℝ) : HasDerivAt L ((v - b) * cauchyPDFReal b a v) v := by
    have hd := ((((hasDerivAt_id' v).sub_const b).pow 2).add_const ((a : ℝ) ^ 2)).log (hD v).ne'
    convert hd.const_mul ((a : ℝ) / (2 * π)) using 1
    simp only [cauchyPDFReal_def, Pi.pow_apply]
    norm_num
    ring
  have hcont : Continuous (cauchyPDFReal b a) := by
    unfold cauchyPDFReal
    exact continuous_const.mul (by exact (by fun_prop : Continuous D).inv₀ fun v ↦ (hD v).ne')
  have hint (R : ℝ) : (∫ v in -R..R, v * cauchyPDFReal b a v) =
      b * (∫ v in -R..R, cauchyPDFReal b a v) + (a : ℝ) / (2 * π) * Real.log (D R / D (-R)) := by
    have heq (v : ℝ) : v * cauchyPDFReal b a v =
        b * cauchyPDFReal b a v + (v - b) * cauchyPDFReal b a v := by ring
    have hi₁ : IntervalIntegrable (fun v ↦ b * cauchyPDFReal b a v) volume (-R) R :=
      (continuous_const.mul hcont).intervalIntegrable ..
    have hi₂ : IntervalIntegrable (fun v ↦ (v - b) * cauchyPDFReal b a v) volume (-R) R :=
      ((continuous_id.sub continuous_const).mul hcont).intervalIntegrable ..
    simp_rw [heq]
    rw [intervalIntegral.integral_add hi₁ hi₂,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hL v) hi₂,
      Real.log_div (hD R).ne' (hD (-R)).ne']
    dsimp [L]
    ring
  have hmass := intervalIntegral_tendsto_integral (integrable_cauchyPDFReal (γ := a) b)
    (Filter.tendsto_neg_atTop_atBot : Filter.Tendsto (fun R : ℝ ↦ -R) _ _) Filter.tendsto_id
  rw [integral_cauchyPDFReal_eq_one b ha.ne'] at hmass
  have hid : Filter.Tendsto (fun R : ℝ ↦ R) Filter.atTop Filter.atTop := Filter.tendsto_id
  have ha0 := hid.const_div_atTop (a : ℝ)
  have hb0 := hid.const_div_atTop b
  have hrat : Filter.Tendsto (fun R : ℝ ↦ D R / D (-R)) Filter.atTop (nhds 1) := by
    have H := (((hb0.const_sub 1).pow 2).add (ha0.pow 2)).div
      (((hb0.const_sub (-1)).pow 2).add (ha0.pow 2)) (by norm_num)
    apply Filter.Tendsto.congr' _ (by simpa using H)
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    dsimp [D]
    field_simp [hR.ne']
  simp_rw [hint]
  simpa using (hmass.const_mul b).add ((hrat.log one_ne_zero).const_mul ((a : ℝ) / (2 * π)))

/-- For `‖z‖ < 1`, the mean voltage equals `Im W` in the symmetric principal-value sense:
`∫₋ᴿᴿ v p(v) dv → Im W` as `R → ∞`, with `p` the transformed angular density. No ordinary
expectation of a Cauchy random variable is asserted.

Hypotheses:
* `‖z‖ < 1`.

Sources: Laing and Omel'chenko (2023), §1 after Eq. (5), mean voltage; limit derived here. -/
theorem mean_voltage {z : ℂ} (hz : ‖z‖ < 1) :
    Filter.Tendsto (fun R : ℝ ↦ ∫ v in -R..R, v * voltageDensity z v)
      Filter.atTop (nhds (rateVoltage z).im) := by
  simp_rw [voltageDensity_eq_cauchy hz]
  exact cauchy_pv _ _ ((firing_flux hz).2 : 0 < (rateVoltage z).re)

end

end Domains.Biology.Neuroscience.ThetaNeuronOttAntonsen
