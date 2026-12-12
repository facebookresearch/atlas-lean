/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.DelayedStemCellCharacteristic
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp

/-! # Simplicity and crossing direction of the delay roots

The sign numerator is the one in Eq. (32), not the printed Eq. (29):
the final mixed term is `−A B′`, not `−B A′`. The calculation does not
infer differentiability of the delay-dependent `B` from `β ∈ C¹`.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Proposition 5.1, Eqs. (30), (32).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Domains.Biology.Dynamics.DelayedStemCells

/-- The derivative in the root variable, holding the delay and coefficients fixed.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Proposition 5.1, Eq. (30). -/
theorem characteristic_hasDerivAt (A B delay : ℝ) (z : ℂ) :
    HasDerivAt (characteristic A B delay) (1 + (B : ℂ) * delay * Complex.exp (-(z * delay))) z := by
  have h := ((hasDerivAt_id' z).mul_const (delay : ℂ)).neg.cexp.const_mul (B : ℂ)
  refine (((hasDerivAt_id' z).add_const (A : ℂ)).fun_sub h).congr_deriv ?_
  simp only [Pi.neg_apply, one_mul]
  ring

/-- Every imaginary root with `A>0` and `τ≥0` is simple: its derivative in
`z` has real part `1+τA`. This also covers the zero root when `B=A`.

Derived here directly at the root, without assuming a root branch first.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Proposition 5.1 and Remark 2. -/
theorem imag_root_simple {A B delay w : ℝ} (hA : 0 < A) (ht : 0 ≤ delay)
    (h : characteristic A B delay ((w : ℂ) * Complex.I) = 0) :
    ∃ D : ℂ, HasDerivAt (characteristic A B delay) D ((w : ℂ) * Complex.I) ∧
      D.re = 1 + delay * A ∧ D ≠ 0 := by
  let z := (w : ℂ) * Complex.I
  have hR : (B : ℂ) * Complex.exp (-(z * delay)) = z + A := (sub_eq_zero.mp h).symm
  refine ⟨1 + (B : ℂ) * delay * Complex.exp (-(z * delay)),
    characteristic_hasDerivAt A B delay z, ?_, ?_⟩
  · rw [show (B : ℂ) * delay * Complex.exp (-(z * delay)) =
        (delay : ℂ) * ((B : ℂ) * Complex.exp (-(z * delay))) by ring, hR]
    simp [z, Complex.mul_re]
  · intro h0
    have h1 := congrArg Complex.re h0
    rw [show (B : ℂ) * delay * Complex.exp (-(z * delay)) =
        (delay : ℂ) * ((B : ℂ) * Complex.exp (-(z * delay))) by ring, hR] at h1
    simp [z, Complex.mul_re] at h1
    nlinarith [mul_nonneg ht hA.le]

/-- The real crossing sign numerator in the negative-feedback regime.
`dA` and `dB` are derivatives with respect to delay along the equilibrium branch.

Derived here from Eq. (30); the final term agrees with Eq. (32).

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Proposition 5.1, Eqs. (30), (32). -/
def crossingNumerator (A B dA dB delay : ℝ) : ℝ :=
  B * (A ^ 2 + dA + A * dA * delay) - B ^ 3 - B ^ 2 * dB * delay - dB * A

/-- On any differentiable root branch through the positive imaginary root,
the derivative satisfies the implicit root equation, including the explicit
`−zτ` dependence and both varying coefficients.

Derived here by differentiating the actual root identity in a neighborhood.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eq. (30). -/
theorem root_velocity_equation {A B : ℝ → ℝ} {z : ℝ → ℂ} {t dA dB : ℝ} {v : ℂ}
    (hA : HasDerivAt A dA t) (hB : HasDerivAt B dB t) (hz : HasDerivAt z v t)
    (hroot : ∀ᶠ s in 𝓝 t, characteristic (A s) (B s) s (z s) = 0) :
    (1 + (B t : ℂ) * t * Complex.exp (-(z t * t))) * v =
      -((dA : ℂ) + ((B t : ℂ) * z t - dB) * Complex.exp (-(z t * t))) := by
  have ht := (hasDerivAt_id' t).ofReal_comp
  have h := (hz.fun_add hA.ofReal_comp).fun_sub
    (hB.ofReal_comp.fun_mul ((hz.fun_mul ht).neg.cexp))
  have h0 := h.congr_of_eventuallyEq (show (fun _ : ℝ => (0 : ℂ)) =ᶠ[𝓝 t]
      (fun s => z s + (A s : ℂ) - (B s : ℂ) * Complex.exp (-(z s * s))) from
      hroot.mono fun _ hx => hx.symm)
  have he := h0.unique (hasDerivAt_const t (0 : ℂ))
  simp only [Pi.neg_apply, Complex.ofReal_one, mul_one] at he
  linear_combination he

/-- Exact real derivative on the imaginary axis. The denominator is positive
when `B<−A<0` and the delay is nonnegative, so the crossing sign is that of
`crossingNumerator`. A zero numerator is not a transverse crossing.

Derived here by solving the real and imaginary parts of the implicit root
velocity equation, without taking a reciprocal of the root derivative.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eqs. (26), (30), (32). -/
theorem root_velocity_real {A B : ℝ → ℝ} {z : ℝ → ℂ} {t dA dB w : ℝ} {v : ℂ}
    (hA : HasDerivAt A dA t) (hB : HasDerivAt B dB t) (hz : HasDerivAt z v t)
    (hroot : ∀ᶠ s in 𝓝 t, characteristic (A s) (B s) s (z s) = 0)
    (hi : z t = (w : ℂ) * Complex.I) (ha : 0 < A t) (hb : B t < -A t) (ht : 0 ≤ t) :
    v.re = crossingNumerator (A t) (B t) dA dB t /
      (-B t * ((1 + t * A t) ^ 2 + (t * w) ^ 2)) := by
  let a := A t
  let b := B t
  have hb0 : b < 0 := hb.trans (neg_lt_zero.mpr ha)
  have hR := hroot.self_of_nhds
  have hBexp : (b : ℂ) * Complex.exp (-(z t * t)) = z t + a :=
    (sub_eq_zero.mp hR).symm
  have hexp : Complex.exp (-(z t * t)) = (z t + a) / b := by
    rw [eq_div_iff (by exact_mod_cast hb0.ne), mul_comm, hBexp]
  have he := root_velocity_equation hA hB hz hroot
  change (1 + (b : ℂ) * t * Complex.exp (-(z t * t))) * v =
    -((dA : ℂ) + ((b : ℂ) * z t - dB) * Complex.exp (-(z t * t))) at he
  rw [show (b : ℂ) * t * Complex.exp (-(z t * t)) =
    (t : ℂ) * ((b : ℂ) * Complex.exp (-(z t * t))) by ring, hBexp, hexp, hi] at he
  have he' : ((1 + (t : ℂ) * ((w : ℂ) * Complex.I + a)) * v) * b =
      -((dA : ℂ) * b + ((b : ℂ) * ((w : ℂ) * Complex.I) - dB) * ((w : ℂ) * Complex.I + a)) := by
    have hn : (b : ℂ) ≠ 0 := by exact_mod_cast hb0.ne
    linear_combination (norm := skip) (b : ℂ) * he
    field_simp [hn]
    ring
  have hr := congrArg Complex.re he'
  have hm := congrArg Complex.im he'
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im, zero_mul, mul_zero, mul_one,
    add_zero, zero_add, sub_zero, zero_sub] at hr hm
  rw [hi] at hR
  have hw := imaginary_frequency_sq hR
  change w ^ 2 = b ^ 2 - a ^ 2 at hw
  have hden : 0 < -b * ((1 + t * a) ^ 2 + (t * w) ^ 2) := by
    have hh : 0 < 1 + t * a := by linarith [mul_nonneg ht ha.le]
    exact mul_pos (neg_pos.mpr hb0) (add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) (sq_nonneg _))
  apply (eq_div_iff hden.ne').2
  change v.re * (-b * ((1 + t * a) ^ 2 + (t * w) ^ 2)) = crossingNumerator a b dA dB t
  unfold crossingNumerator
  linear_combination -(1 + t * a) * hr - (t * w) * hm - (b + t * dB) * hw

/-- Transversality of a differentiable root branch is equivalent to the
nonzero corrected sign numerator; positivity gives a rightward crossing.

Derived here from the exact real velocity and its positive denominator.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Proposition 5.1, Eq. (32). -/
theorem root_velocity_sign {A B : ℝ → ℝ} {z : ℝ → ℂ} {t dA dB w : ℝ} {v : ℂ}
    (hA : HasDerivAt A dA t) (hB : HasDerivAt B dB t) (hz : HasDerivAt z v t)
    (hroot : ∀ᶠ s in 𝓝 t, characteristic (A s) (B s) s (z s) = 0)
    (hi : z t = (w : ℂ) * Complex.I) (ha : 0 < A t) (hb : B t < -A t) (ht : 0 ≤ t) :
    (0 < v.re ↔ 0 < crossingNumerator (A t) (B t) dA dB t) ∧
      (v.re = 0 ↔ crossingNumerator (A t) (B t) dA dB t = 0) := by
  have hn : 0 < -B t := by linarith
  have hp : 0 < 1 + t * A t := by linarith [mul_nonneg ht ha.le]
  have hden := mul_pos hn (add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (sq_nonneg (t * w)))
  rw [root_velocity_real hA hB hz hroot hi ha hb ht]
  simp only [div_pos_iff_of_pos_right hden, div_eq_zero_iff, or_iff_left hden.ne',
    iff_self, and_self]

end Domains.Biology.Dynamics.DelayedStemCells
