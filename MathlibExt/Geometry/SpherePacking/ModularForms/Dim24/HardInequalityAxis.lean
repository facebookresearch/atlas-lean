/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`SpherePacking/ModularForms/Delta.lean`
(Sphere-Packing-Lean, https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean, at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef):
Copyright (c) the Sphere-Packing-Lean contributors; the source file carries no copyright line
or author list of its own.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Changes made: ported to Lean 4.36 and Mathlib v4.36.0, moved into the `MathlibExt` namespace,
and adapted the statements and proofs to this file and to the current Mathlib API.
-/

module

public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.JLemmas
import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.NumberTheory.ModularForms.SlashGenerators.Helpers

/-!
# The auxiliary function `h` of the "harder" inequality and its positivity

This file prepares the proof of the "harder" inequality [CKMRV, (4.5), Lemma A.3], following
[Lee, §6.3]. Write `τ` for a point `iτ` of the imaginary axis and set

* `u(τ) = 1/(π τ³) - 10/(3 π² τ²)`,
* `v(τ) = D u = 3/(2 π² τ⁴) - 10/(3 π³ τ³)` and `D v = 3/(π³ τ⁵) - 5/(π⁴ τ⁴)`, where
  `D = -(2π)⁻¹ d/dτ`,
* `h(τ) = 7560 X₈,₂(iτ) - ((37 E₄ - E₂²)/24)(iτ) u(τ) - (1/2) E₂(iτ) v(τ) + (D v)(τ)`
  [Lee, (70)], with `7560 X₈,₂ = (5 E₄² + 2 E₂ E₆ - 7 E₂² E₄)/48`.

Using `E₂(i/t) = -t² E₂(it) + 6t/π`, `E₄(i/t) = t⁴ E₄(it)` and `E₆(i/t) = -t⁶ E₆(it)`, one finds
[Lee, (71)] `t⁻⁸ h(1/t) = 7560 X₈,₂(it) + (πt)⁻¹ R(t)` with
`R(t) = (7 E₂ E₄ - E₆)/4 - (37 E₄ - E₂²)/24 - (πt)⁻¹ J₁`, all forms at `it`. For
`t ≥ 10/(3π)` we have `(πt)⁻¹ ≤ 3/10`, so `R ≥ (7/4) J₃ + (3/40) J₂ > 0` [Lee, (72), (75)-(77)],
hence `h > 0` on `(0, 3π/10]`.

We also prove `Δ(it) < e^{-2πt}` [Lee, Lemma 6.7].

## Main definitions

* `ΔReal`: `t ↦ Δ(it)` as a real function.
* `leeU`, `leeV`, `leeDV`: the functions `u`, `v` and `D v`.
* `leeHPoly`, `leeR`: `h` and `R` as functions of the values of `E₂`, `E₄`, `E₆`.
* `leeH`: the function `h`.

## Main statements

* `Delta_imag_axis_lt_exp`: [Lee, Lemma 6.7, (67)].
* `ΔReal_inv`, `E₂_re_inv`, `E₄_re_inv`, `E₆_re_inv`: the `S`-transformations on the axis.
* `hasDerivAt_leeU`, `hasDerivAt_leeV`: `u' = -2π v` and `v' = -2π D v`.
* `leeHPoly_S`: the `S`-identity [Lee, (71)].
* `leeH_pos`: `h > 0` on `(0, 3π/10]` [Lee, (72)-(77)].

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Appendix A.
* [Lee] S. Lee, *Algebraic proof of modular form inequalities for optimal sphere packings*,
  arXiv:2406.14659, Section 6.3.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24
open ModularForm (E₄ E₆)
open EisensteinSeries

open MathlibExt.Discriminant MathlibExt.ImaginaryAxis MathlibExt.Quasimodular
  MathlibExt.SlashGenerators

open UpperHalfPlane hiding I
open Complex Filter Topology ModularGroup

open scoped Real

noncomputable section

/-- The real function $t \mapsto \operatorname{Re} \Delta(it)$; for $t \le 0$ its value is $0$. -/
@[expose] public def _root_.MathlibExt.Discriminant.ΔReal (t : ℝ) : ℝ := (Δ.resToImagAxis t).re

/-! ### The `S`-transformations on the imaginary axis -/

/-- For $t > 0$, $\operatorname{Re} \Delta(i/t) = t^{12} \operatorname{Re} \Delta(it)$. -/
public theorem _root_.MathlibExt.Discriminant.ΔReal_inv
    {t : ℝ} (ht : 0 < t) : ΔReal t⁻¹ = t ^ 12 * ΔReal t := by
  have h := Δ_S_transform (axisPt t ht)
  rw [S_smul_axisPt ht, coe_axisPt, mul_pow, show I ^ (12 : ℕ) = (I ^ 2) ^ 6 by ring, I_sq] at h
  unfold ΔReal
  rw [resToImagAxis_eq_axisPt _ (inv_pos.2 ht), h, resToImagAxis_eq_axisPt _ ht,
    show (-1 : ℂ) ^ 6 * (t : ℂ) ^ 12 = ((t ^ 12 : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul]

/-- `E₂(i/t) = -t² E₂(it) + 6t/π`. -/
private theorem E₂_re_inv {t : ℝ} (ht : 0 < t) :
    (E2.resToImagAxis t⁻¹).re = -t ^ 2 * (E2.resToImagAxis t).re + 6 * t / π := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h := E₂_S_transform (axisPt t ht)
  rw [S_smul_axisPt ht, coe_axisPt, E₂_imag_axis_real.apply_axisPt ht] at h
  have h1 : (π : ℂ) * I * (I * t) = -(π * t) := by linear_combination (π * t : ℂ) * I_sq
  rw [h1, mul_pow, I_sq] at h
  rw [resToImagAxis_eq_axisPt _ (inv_pos.2 ht), h,
    show -1 * (t : ℂ) ^ 2 * (((E2.resToImagAxis t).re : ℂ) + 6 / -(π * t)) =
      ((-t ^ 2 * (E2.resToImagAxis t).re + 6 * t / π : ℝ) : ℂ) by push_cast; field_simp; ring,
    Complex.ofReal_re]

/-- `E₄(i/t) = t⁴ E₄(it)`. -/
private theorem E₄_re_inv {t : ℝ} (ht : 0 < t) :
    ((E₄ : ℍ → ℂ).resToImagAxis t⁻¹).re = t ^ 4 * ((E₄ : ℍ → ℂ).resToImagAxis t).re := by
  have h := E₄_S_transform (axisPt t ht)
  rw [S_smul_axisPt ht, coe_axisPt, mul_pow, I_pow_four, one_mul] at h
  rw [resToImagAxis_eq_axisPt _ (inv_pos.2 ht), h, resToImagAxis_eq_axisPt _ ht,
    show (t : ℂ) ^ 4 = ((t ^ 4 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]

/-- `E₆(i/t) = -t⁶ E₆(it)`. -/
private theorem E₆_re_inv {t : ℝ} (ht : 0 < t) :
    ((E₆ : ℍ → ℂ).resToImagAxis t⁻¹).re = -(t ^ 6 * ((E₆ : ℍ → ℂ).resToImagAxis t).re) := by
  have h := E₆_S_transform (axisPt t ht)
  rw [S_smul_axisPt ht, coe_axisPt, mul_pow, show I ^ (6 : ℕ) = (I ^ 2) ^ 3 by ring, I_sq] at h
  rw [resToImagAxis_eq_axisPt _ (inv_pos.2 ht), h, resToImagAxis_eq_axisPt _ ht,
    show (-1 : ℂ) ^ 3 * (t : ℂ) ^ 6 = ((-t ^ 6 : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul]
  ring

/-! ### `Δ(it) < e^{-2πt}` -/

/-- [Lee, Lemma 6.7, (67)] For $t > 0$, $\operatorname{Re} \Delta(it) < e^{-2\pi t}$. -/
public theorem _root_.MathlibExt.Discriminant.Delta_imag_axis_lt_exp
    {t : ℝ} (ht : 0 < t) : ΔReal t < Real.exp (-2 * π * t) := by
  have hlt1 : ∀ n : ℕ, Real.exp (-(2 * π * ((n + 1) : ℝ) * t)) < 1 := fun n =>
    (Real.exp_lt_one_iff).2 (neg_lt_zero.2 (by positivity))
  have hpos : ∀ n : ℕ, 0 < (1 - Real.exp (-(2 * π * ((n + 1) : ℝ) * t))) ^ 24 := fun n =>
    pow_pos (sub_pos.2 (hlt1 n)) _
  have hlt : ∀ n : ℕ, (1 - Real.exp (-(2 * π * ((n + 1) : ℝ) * t))) ^ 24 < 1 := fun n =>
    pow_lt_one₀ (sub_pos.2 (hlt1 n)).le (sub_lt_self _ (Real.exp_pos _)) (by norm_num)
  have hsum_log : Summable
      (fun n : ℕ => Real.log ((1 - Real.exp (-(2 * π * ((n + 1) : ℝ) * t))) ^ 24)) := by
    simp only [Real.log_pow, Nat.cast_ofNat, ← smul_eq_mul]
    refine (Real.summable_log_one_add_of_summable ?_).const_smul _
    refine .neg ?_
    have h0 : Summable (fun n : ℕ => Real.exp (n * (-(2 * π * t)))) :=
      Real.summable_exp_nat_mul_iff.mpr
        (by simpa using (neg_lt_zero.mpr (by positivity : 0 < 2 * π * t)))
    simpa [Nat.cast_add, Nat.cast_one, mul_comm, mul_left_comm, mul_assoc] using
      ((summable_nat_add_iff 1).2 h0)
  have hlog_neg : ∀ n : ℕ,
      Real.log ((1 - Real.exp (-(2 * π * ((n + 1) : ℝ) * t))) ^ 24) < 0 := fun n =>
    Real.log_neg (hpos n) (hlt n)
  have htsum : ∑' n : ℕ, Real.log ((1 - Real.exp (-(2 * π * ((n + 1) : ℝ) * t))) ^ 24) < 0 := by
    have h := hsum_log.neg.tsum_pos (fun n => (neg_pos.2 (hlog_neg n)).le) 0
      (neg_pos.2 (hlog_neg 0))
    rw [tsum_neg] at h
    linarith
  have hprod : ∏' n : ℕ, (1 - Real.exp (-(2 * π * ((n + 1) : ℝ) * t))) ^ 24 < 1 := by
    rw [← Real.rexp_tsum_eq_tprod hpos hsum_log]
    exact (Real.exp_lt_one_iff).2 htsum
  unfold ΔReal
  rw [re_resToImagAxis_Δ_eq_tprod t ht]
  calc _ < Real.exp (-2 * π * t) * 1 := mul_lt_mul_of_pos_left hprod (Real.exp_pos _)
    _ = _ := mul_one _

/-! ### The functions `u`, `v`, `D v` -/

/-- Lee's function $u(\tau) = \frac{1}{\pi \tau^3} - \frac{10}{3 \pi^2 \tau^2}$ [Lee, (68)], for
real $\tau$ (with the convention $0^{-1} = 0$, so $u(0) = 0$). -/
@[expose] public def leeU (τ : ℝ) : ℝ := (π * τ ^ 3)⁻¹ - 10 / 3 * (π ^ 2 * τ ^ 2)⁻¹

/-- The function $v(\tau) = \frac{3}{2 \pi^2 \tau^4} - \frac{10}{3 \pi^3 \tau^3}$ for real $\tau$
(with the convention $0^{-1} = 0$, so $v(0) = 0$); `hasDerivAt_leeU` states that
$u' = -2\pi v$ on $(0, \infty)$, where $u$ is `leeU`. -/
@[expose] public def leeV (τ : ℝ) : ℝ := 3 / 2 * (π ^ 2 * τ ^ 4)⁻¹ - 10 / 3 * (π ^ 3 * τ ^ 3)⁻¹

/-- The function $(Dv)(\tau) = \frac{3}{\pi^3 \tau^5} - \frac{5}{\pi^4 \tau^4}$ for real $\tau$
(with the convention $0^{-1} = 0$, so its value at $0$ is $0$); `hasDerivAt_leeV` states that
$v' = -2\pi\,(Dv)$ on $(0, \infty)$, where $v$ is `leeV`. -/
@[expose] public def leeDV (τ : ℝ) : ℝ := 3 * (π ^ 3 * τ ^ 5)⁻¹ - 5 * (π ^ 4 * τ ^ 4)⁻¹

/-- For $\tau > 0$, Lee's function $u(\tau) = \frac{1}{\pi \tau^3} - \frac{10}{3 \pi^2 \tau^2}$ has
derivative $-2\pi\,v(\tau)$ at $\tau$, where
$v(\tau) = \frac{3}{2 \pi^2 \tau^4} - \frac{10}{3 \pi^3 \tau^3}$. -/
public theorem hasDerivAt_leeU {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt leeU (-2 * π * leeV τ) τ := by
  have hπ := Real.pi_pos
  have h1 := ((hasDerivAt_pow 3 τ).const_mul π).inv (by positivity)
  have h2 := (((hasDerivAt_pow 2 τ).const_mul (π ^ 2)).inv (by positivity)).const_mul (10 / 3)
  refine (h1.sub h2).congr_deriv ?_
  unfold leeV
  norm_num
  field_simp
  ring

/-- For $\tau > 0$, the function
$v(\tau) = \frac{3}{2 \pi^2 \tau^4} - \frac{10}{3 \pi^3 \tau^3}$ has derivative
$-2\pi\,(Dv)(\tau)$ at $\tau$, where
$(Dv)(\tau) = \frac{3}{\pi^3 \tau^5} - \frac{5}{\pi^4 \tau^4}$. -/
public theorem hasDerivAt_leeV {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt leeV (-2 * π * leeDV τ) τ := by
  have hπ := Real.pi_pos
  have h1 := (((hasDerivAt_pow 4 τ).const_mul (π ^ 2)).inv (by positivity)).const_mul (3 / 2)
  have h2 := (((hasDerivAt_pow 3 τ).const_mul (π ^ 3)).inv (by positivity)).const_mul (10 / 3)
  refine (h1.sub h2).congr_deriv ?_
  unfold leeDV
  norm_num
  field_simp
  ring

/-- Lee's function $u(\tau) = \frac{1}{\pi \tau^3} - \frac{10}{3 \pi^2 \tau^2}$ vanishes at
$\tau = 3\pi/10$. -/
public theorem leeU_endpoint : leeU (3 * π / 10) = 0 := by
  have hπ := Real.pi_pos
  unfold leeU
  field_simp
  ring

/-- The function $v(\tau) = \frac{3}{2 \pi^2 \tau^4} - \frac{10}{3 \pi^3 \tau^3}$ is positive at
$\tau = 3\pi/10$. -/
public theorem leeV_endpoint_pos : 0 < leeV (3 * π / 10) := by
  have hπ := Real.pi_pos
  have h : leeV (3 * π / 10) = 5000 / (81 * π ^ 6) := by
    unfold leeV
    field_simp
    ring
  rw [h]
  positivity

/-- For $t > 0$, Lee's function $u(\tau) = \frac{1}{\pi \tau^3} - \frac{10}{3 \pi^2 \tau^2}$
satisfies $u(1/t) = \frac{t^2}{\pi}\left(t - \frac{10}{3\pi}\right)$. -/
public theorem leeU_inv {t : ℝ} (ht : 0 < t) : leeU t⁻¹ = t ^ 2 / π * (t - 10 / (3 * π)) := by
  have hπ := Real.pi_pos
  unfold leeU
  field_simp

/-! ### The function `h` and the `S`-identity -/

/-- Lee's function $R$ [Lee, (71), (72)], as a function of real numbers $e_2, e_4, e_6, t$
(standing for $E_2(it)$, $E_4(it)$, $E_6(it)$ and $t$):

$$R(e_2, e_4, e_6, t) = \frac{7 e_2 e_4 - e_6}{4} - \frac{37 e_4 - e_2^2}{24} -
\frac{1}{\pi t}\left(\frac{5 e_2^2 + 4 e_4}{36} - \frac{e_2}{4}\right),$$

with the convention $0^{-1} = 0$ at $t = 0$. -/
@[expose] public def leeR (e₂ e₄ e₆ t : ℝ) : ℝ :=
  (7 * e₂ * e₄ - e₆) / 4 - (37 * e₄ - e₂ ^ 2) / 24 -
    (π * t)⁻¹ * ((5 * e₂ ^ 2 + 4 * e₄) / 36 - e₂ / 4)

/-- Lee's function $h$ of [Lee, (70)] as a function of real numbers $e_2, e_4, e_6, \tau$
(standing for $E_2(i\tau)$, $E_4(i\tau)$, $E_6(i\tau)$ and $\tau$):

$$H(e_2, e_4, e_6, \tau) = \frac{5 e_4^2 + 2 e_2 e_6 - 7 e_2^2 e_4}{48} -
\frac{37 e_4 - e_2^2}{24}\,u(\tau) - \frac{e_2}{2}\,v(\tau) + (Dv)(\tau),$$

where $u$, $v$ and $Dv$ are `leeU`, `leeV` and `leeDV`. -/
@[expose] public def leeHPoly (e₂ e₄ e₆ τ : ℝ) : ℝ :=
  (5 * e₄ ^ 2 + 2 * e₂ * e₆ - 7 * e₂ ^ 2 * e₄) / 48 - (37 * e₄ - e₂ ^ 2) / 24 * leeU τ -
    e₂ / 2 * leeV τ + leeDV τ

/-- [Lee, (71)] The $S$-identity for Lee's function $H$ (`leeHPoly`) and $R$ (`leeR`): for real
$e_2, e_4, e_6$ and $t > 0$,

$$H\!\left(-t^2 e_2 + \frac{6t}{\pi},\ t^4 e_4,\ -t^6 e_6,\ \frac1t\right) =
t^8 \left(\frac{5 e_4^2 + 2 e_2 e_6 - 7 e_2^2 e_4}{48} +
\frac{1}{\pi t}\,R(e_2, e_4, e_6, t)\right).$$
-/
public theorem leeHPoly_S (e₂ e₄ e₆ : ℝ) {t : ℝ} (ht : 0 < t) :
    leeHPoly (-t ^ 2 * e₂ + 6 * t / π) (t ^ 4 * e₄) (-(t ^ 6 * e₆)) t⁻¹ =
      t ^ 8 * ((5 * e₄ ^ 2 + 2 * e₂ * e₆ - 7 * e₂ ^ 2 * e₄) / 48 +
        (π * t)⁻¹ * leeR e₂ e₄ e₆ t) := by
  have hπ := Real.pi_pos
  unfold leeHPoly leeR leeU leeV leeDV
  field_simp
  ring

/-- Lee's function $h$ of [Lee, (70)]: for real $\tau$,
$h(\tau) = H(e_2, e_4, e_6, \tau)$ with $e_k = \operatorname{Re} E_k(i\tau)$ (all $0$ when
$\tau \le 0$), where $H$ is `leeHPoly`; that is,

$$h(\tau) = \frac{5 e_4^2 + 2 e_2 e_6 - 7 e_2^2 e_4}{48} -
\frac{37 e_4 - e_2^2}{24}\,u(\tau) - \frac{e_2}{2}\,v(\tau) + (Dv)(\tau).$$
-/
@[expose] public def leeH (τ : ℝ) : ℝ :=
  leeHPoly (E2.resToImagAxis τ).re ((E₄ : ℍ → ℂ).resToImagAxis τ).re
    ((E₆ : ℍ → ℂ).resToImagAxis τ).re τ

/-- For $t > 0$, with $e_k = \operatorname{Re} E_k(it)$,
$\operatorname{Re} X_{8,2}(it) = \big(5 e_4^2 + 2 e_2 e_6 - 7 e_2^2 e_4\big)/362880$. -/
public theorem X₈₂_re_eq {t : ℝ} (ht : 0 < t) :
    (X₈₂.resToImagAxis t).re = (5 * ((E₄ : ℍ → ℂ).resToImagAxis t).re ^ 2 +
      2 * (E2.resToImagAxis t).re * ((E₆ : ℍ → ℂ).resToImagAxis t).re -
      7 * (E2.resToImagAxis t).re ^ 2 * ((E₄ : ℍ → ℂ).resToImagAxis t).re) / 362880 := by
  rw [resToImagAxis_eq_axisPt X₈₂ ht]
  unfold X₈₂
  rw [E₂_imag_axis_real.apply_axisPt ht, E₄_imag_axis_real.apply_axisPt ht,
    E₆_imag_axis_real.apply_axisPt ht,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_ofNat 2, ← Complex.ofReal_ofNat 7,
    ← Complex.ofReal_ofNat 362880]
  norm_cast

private lemma leeJ₁_re_eq {t : ℝ} (ht : 0 < t) :
    (leeJ₁.resToImagAxis t).re = (5 * (E2.resToImagAxis t).re ^ 2 +
      4 * ((E₄ : ℍ → ℂ).resToImagAxis t).re) / 36 - (E2.resToImagAxis t).re / 4 := by
  rw [resToImagAxis_eq_axisPt leeJ₁ ht]
  unfold leeJ₁
  rw [E₂_imag_axis_real.apply_axisPt ht, E₄_imag_axis_real.apply_axisPt ht,
    show ((5 : ℂ) * ((E2.resToImagAxis t).re : ℂ) ^ 2 + 4 * (((E₄ : ℍ → ℂ).resToImagAxis t).re
      : ℂ)) / 36 - ((E2.resToImagAxis t).re : ℂ) / 4 = (((5 * (E2.resToImagAxis t).re ^ 2 +
      4 * ((E₄ : ℍ → ℂ).resToImagAxis t).re) / 36 - (E2.resToImagAxis t).re / 4 : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re]

private lemma leeJ₂_re_eq {t : ℝ} (ht : 0 < t) :
    (leeJ₂.resToImagAxis t).re =
      (E2.resToImagAxis t).re - ((E₆ : ℍ → ℂ).resToImagAxis t).re := by
  rw [resToImagAxis_eq_axisPt leeJ₂ ht]
  unfold leeJ₂
  rw [E₂_imag_axis_real.apply_axisPt ht, E₆_imag_axis_real.apply_axisPt ht,
    ← Complex.ofReal_sub, Complex.ofReal_re]

private lemma leeJ₃_re_eq {t : ℝ} (ht : 0 < t) :
    (leeJ₃.resToImagAxis t).re = (E2.resToImagAxis t).re * ((E₄ : ℍ → ℂ).resToImagAxis t).re -
      9 / 10 * ((E₄ : ℍ → ℂ).resToImagAxis t).re -
      1 / 10 * ((E₆ : ℍ → ℂ).resToImagAxis t).re := by
  rw [resToImagAxis_eq_axisPt leeJ₃ ht]
  unfold leeJ₃
  rw [E₂_imag_axis_real.apply_axisPt ht, E₄_imag_axis_real.apply_axisPt ht,
    E₆_imag_axis_real.apply_axisPt ht,
    show ((E2.resToImagAxis t).re : ℂ) * (((E₄ : ℍ → ℂ).resToImagAxis t).re : ℂ) -
      9 / 10 * (((E₄ : ℍ → ℂ).resToImagAxis t).re : ℂ) -
      1 / 10 * (((E₆ : ℍ → ℂ).resToImagAxis t).re : ℂ) =
      (((E2.resToImagAxis t).re * ((E₄ : ℍ → ℂ).resToImagAxis t).re -
      9 / 10 * ((E₄ : ℍ → ℂ).resToImagAxis t).re -
      1 / 10 * ((E₆ : ℍ → ℂ).resToImagAxis t).re : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]

/-- [Lee, (72)-(77)] `R(t) > 0` for `t ≥ 10/(3π)`: there `(πt)⁻¹ ≤ 3/10`, and
`R = (7/4) J₃ + (3/40) J₂ + (3/10 - (πt)⁻¹) J₁` with `J₁, J₂ > 0` and `J₃ > 0` (as `t ≥ 1`). -/
private theorem leeR_pos {t : ℝ} (ht : 10 / (3 * π) ≤ t) :
    0 < leeR (E2.resToImagAxis t).re ((E₄ : ℍ → ℂ).resToImagAxis t).re
      ((E₆ : ℍ → ℂ).resToImagAxis t).re t := by
  have hπ := Real.pi_pos
  have hπ3 : π < 10 / 3 := by linarith [Real.pi_lt_d2]
  have ht1 : 1 ≤ t := by
    refine le_trans ?_ ht
    rw [le_div_iff₀ (by positivity)]
    linarith
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht1
  have hs0 : 0 < (π * t)⁻¹ := by positivity
  have hs : (π * t)⁻¹ ≤ 3 / 10 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    rw [div_le_iff₀ (by positivity)] at ht
    linarith
  have hJ1 := leeJ₁_pos.2 t ht0
  have hJ2 := leeJ₂_pos.2 t ht0
  have hJ3 := leeJ₃_pos ht1
  rw [leeJ₁_re_eq ht0] at hJ1
  rw [leeJ₂_re_eq ht0] at hJ2
  rw [leeJ₃_re_eq ht0] at hJ3
  unfold leeR
  nlinarith [mul_nonneg (sub_nonneg.2 hs) hJ1.le]

/-- [Lee, proof of Prop. 6.8] Lee's function $h$ (`leeH`) is positive on $(0, 3\pi/10]$: for
$0 < \tau \le 3\pi/10$, $h(\tau) > 0$. -/
public theorem leeH_pos {τ : ℝ} (hτ : 0 < τ) (hτ0 : τ ≤ 3 * π / 10) : 0 < leeH τ := by
  have hπ := Real.pi_pos
  set t := τ⁻¹ with ht_def
  have ht : 0 < t := inv_pos.2 hτ
  have hτt : τ = t⁻¹ := (inv_inv τ).symm
  have htlow : 10 / (3 * π) ≤ t := by
    rw [ht_def, show 10 / (3 * π) = (3 * π / 10)⁻¹ by field_simp]
    exact inv_anti₀ hτ hτ0
  rw [hτt]
  unfold leeH
  rw [E₂_re_inv ht, E₄_re_inv ht, E₆_re_inv ht, leeHPoly_S _ _ _ ht]
  have hX := X₈₂_pos.2 t ht
  rw [X₈₂_re_eq ht] at hX
  have hR := leeR_pos htlow
  have hs0 : 0 < (π * t)⁻¹ := by positivity
  have hpoly : 0 < (5 * ((E₄ : ℍ → ℂ).resToImagAxis t).re ^ 2 +
      2 * (E2.resToImagAxis t).re * ((E₆ : ℍ → ℂ).resToImagAxis t).re -
      7 * (E2.resToImagAxis t).re ^ 2 * ((E₄ : ℍ → ℂ).resToImagAxis t).re) / 48 := by
    have := div_pos_iff.1 hX
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · positivity
    · norm_num at h2
  exact mul_pos (by positivity) (add_pos hpoly (mul_pos hs0 hR))

end

end MathlibExt.Geometry.SpherePacking.Dim24
