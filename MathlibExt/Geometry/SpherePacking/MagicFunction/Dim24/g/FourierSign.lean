/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`SpherePacking/UpperBound.lean`
(Sphere-Packing-Lean, https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean, at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef):
Copyright (c) the Sphere-Packing-Lean contributors; the source file carries no copyright line
or author list of its own.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Changes made: ported to Lean 4.36 and Mathlib v4.36.0, moved into the `MathlibExt` namespace,
and adapted the statements and proofs to this file and to the current Mathlib API.
-/
module

public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.g.Realness
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.g.Signs
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The sign condition on the Fourier transform of the 24-dimensional magic function

Unlike in dimension 8, the kernel `B₂₄` of the Laplace representation of `𝓕 f₂₄` grows like
`t e^{2πt}`, so that representation only converges for `‖x‖² > 2`. Following [CKMRV, pp. 12–13]
we split the integral at `t = 1` and subtract the main term
`m₂₄ t = (725760/π) e^{2πt} (t - 10/(3π))` of `B₂₄` on `[1, ∞)`: for `u = ‖x‖² > 0` with `u ≠ 2, 4`,
`𝓕 f₂₄ x = (π/28304640) sin²(πu/2) (∫₀¹ B₂₄(t) e^{-πut} dt + ∫₁^∞ (B₂₄ - m₂₄)(t) e^{-πut} dt
  + 241920 ((10 - 3π)(2 - u) + 3) / (π³ (u - 2)²) e^{-π(u-2)})`.
We derive this identity from the "another integral" representations of `a₂₄` and `b₂₄`
[CKMRV, (2.10), p. 10] by an exact computation. For `0 < u < 2` each of the three terms is
nonnegative, by `B₂₄ > 0` [CKMRV, (4.4)], `m₂₄ ≤ B₂₄` on `[1, ∞)` [CKMRV, (4.5)] and `π < 10/3`;
for `u > 2` the last term is the Laplace transform of `m₂₄` on `(1, ∞)` and the bracket is
`∫₀^∞ B₂₄(t) e^{-πut} dt ≥ 0` [CKMRV, (4.2), (4.4)]. The cases `u = 2, 4` follow by continuity and
`u = 0` from `𝓕 f₂₄ 0 = 1`.

## Main statements

* `fourier_f₂₄_apply_eq`: the split representation of `𝓕 f₂₄ x` for `‖x‖² ∉ {0, 2, 4}`.
* `re_fourier_f₂₄_nonneg`: `0 ≤ (𝓕 f₂₄ x).re` for every `x`.

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Section 4.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24

open scoped FourierTransform SchwartzMap Topology
open Complex Real SchwartzMap MeasureTheory Filter Set b.RealIntegrals
open MathlibExt.Geometry.SpherePacking.MagicFunction.g.CohnElkies
  (integral_exp_neg_pi_mul_Ioi integral_mul_exp_neg_pi_mul_Ioi)

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

noncomputable section

/-! ### The remainder kernel -/

/-- The linear part `(113218560/π) t - 148780800/π²` of `B₂₄ - m₂₄` at infinity. -/
private def lin₂₄ (t : ℝ) : ℝ := 113218560 / π * t - 148780800 / π ^ 2

/-- For `t > 0`, the two remainders of the "another integral" representations combine into
`B₂₄ - m₂₄ - lin₂₄`. -/
private lemma kernel_eq {t : ℝ} (ht : 0 < t) (u : ℝ) :
    ((t : ℂ) ^ 10 * φ₂₄'' (I / t) - p₂₄ t) * Real.exp (-π * u * t) +
      ((432 / π ^ 2 : ℝ) : ℂ) * ((ψI₂₄' (I * t) - 2 * Real.exp (4 * π * t) +
        464 * Real.exp (2 * π * t) - 172128) * Real.exp (-π * u * t)) =
      (((B₂₄ t - m₂₄ t - lin₂₄ t) * Real.exp (-π * u * t) : ℝ) : ℂ) := by
  have hφ : φ₂₄'' (I / t) = ((φ₂₄'' (I / t)).re : ℂ) :=
    Complex.ext rfl (by simp [im_φ₂₄''_I_div ht])
  have hψ : ψI₂₄' (I * t) = ((ψI₂₄' (I * t)).re : ℂ) :=
    Complex.ext rfl (by simp [im_ψI₂₄'_I_mul ht])
  rw [hφ, hψ, B₂₄, m₂₄, p₂₄, lin₂₄]
  push_cast
  ring

/-- The remainder kernel `B₂₄ - m₂₄ - lin₂₄` is Laplace integrable on `(0, ∞)` for `u ≥ 0`. -/
private lemma integrableOn_kernel {u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn (fun t : ℝ => (B₂₄ t - m₂₄ t - lin₂₄ t) * Real.exp (-π * u * t)) (Ioi 0) := by
  have hA : IntegrableOn (fun t : ℝ => ((t : ℂ) ^ 10 * φ₂₄'' (I / t) - p₂₄ t) *
      (Real.exp (-π * u * t) : ℂ)) (Ioi 0) := aAnotherIntegrand₂₄_integrableOn hu
  have hB : IntegrableOn (fun t : ℝ => (ψI₂₄' (I * t) - 2 * Real.exp (4 * π * t) +
      464 * Real.exp (2 * π * t) - 172128) * (Real.exp (-π * u * t) : ℂ)) (Ioi 0) :=
    bAnotherIntegrand₂₄_integrableOn hu
  refine IntegrableOn.congr_fun (Integrable.re (Integrable.add hA
    (Integrable.const_mul hB ((432 / π ^ 2 : ℝ) : ℂ)))) (fun t (ht : 0 < t) => ?_)
    measurableSet_Ioi
  simp only [Pi.add_apply, RCLike.re_to_complex]
  rw [kernel_eq ht u, Complex.ofReal_re]

/-- `t ↦ t e^{-πut}` is integrable on `(0, ∞)` for `u > 0`. -/
private lemma integrableOn_id_mul_exp {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-π * u * t)) (Ioi 0) :=
  Integrable.of_integral_ne_zero (by
    rw [integral_mul_exp_neg_pi_mul_Ioi hu]
    exact one_div_ne_zero (pow_ne_zero 2 (mul_pos pi_pos hu).ne'))

/-- `t ↦ e^{-πut}` is integrable on `(0, ∞)` for `u > 0`. -/
private lemma integrableOn_exp {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ => Real.exp (-π * u * t)) (Ioi 0) :=
  Integrable.of_integral_ne_zero (by
    rw [integral_exp_neg_pi_mul_Ioi hu]
    exact one_div_ne_zero (mul_pos pi_pos hu).ne')

/-- The linear part is Laplace integrable on `(0, ∞)` for `u > 0`. -/
private lemma integrableOn_lin {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ => lin₂₄ t * Real.exp (-π * u * t)) (Ioi 0) :=
  IntegrableOn.congr_fun (Integrable.sub
    (Integrable.const_mul (integrableOn_id_mul_exp hu) (113218560 / π))
    (Integrable.const_mul (integrableOn_exp hu) (148780800 / π ^ 2)))
    (fun t _ => (by rw [lin₂₄]; ring :
      113218560 / π * (t * Real.exp (-π * u * t)) - 148780800 / π ^ 2 * Real.exp (-π * u * t) =
        lin₂₄ t * Real.exp (-π * u * t)))
    measurableSet_Ioi

/-- The Laplace transform of the linear part on `(0, ∞)`. -/
private lemma integral_lin {u : ℝ} (hu : 0 < u) :
    ∫ t in Ioi (0 : ℝ), lin₂₄ t * Real.exp (-π * u * t) =
      113218560 / π * (1 / (π * u) ^ 2) - 148780800 / π ^ 2 * (1 / (π * u)) := by
  rw [← integral_mul_exp_neg_pi_mul_Ioi hu, ← integral_exp_neg_pi_mul_Ioi hu,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (Integrable.const_mul (integrableOn_id_mul_exp hu) _)
      (Integrable.const_mul (integrableOn_exp hu) _)]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ => (by rw [lin₂₄]; ring :
    lin₂₄ t * Real.exp (-π * u * t) =
      113218560 / π * (t * Real.exp (-π * u * t)) - 148780800 / π ^ 2 * Real.exp (-π * u * t))

/-- `(B₂₄ - m₂₄) e^{-πut}` is integrable on `(0, ∞)` for `u > 0`. -/
private lemma integrableOn_B₂₄_sub_m₂₄ {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ => (B₂₄ t - m₂₄ t) * Real.exp (-π * u * t)) (Ioi 0) :=
  IntegrableOn.congr_fun (Integrable.add (integrableOn_kernel hu.le) (integrableOn_lin hu))
    (fun t _ => (by ring :
      (B₂₄ t - m₂₄ t - lin₂₄ t) * Real.exp (-π * u * t) + lin₂₄ t * Real.exp (-π * u * t) =
        (B₂₄ t - m₂₄ t) * Real.exp (-π * u * t)))
    measurableSet_Ioi

/-- For `u > 2`, `m₂₄ e^{-πut}` is integrable on `(1, ∞)`. -/
private lemma integrableOn_m₂₄ {u : ℝ} (hu : 2 < u) :
    IntegrableOn (fun t : ℝ => m₂₄ t * Real.exp (-π * u * t)) (Ioi 1) := by
  have hv : 0 < u - 2 := sub_pos.2 hu
  refine IntegrableOn.congr_fun (IntegrableOn.mono_set (Integrable.add
    (Integrable.const_mul (integrableOn_id_mul_exp hv) (725760 / π))
    (Integrable.const_mul (integrableOn_exp hv) (-(725760 / π * (10 / (3 * π))))))
    (Ioi_subset_Ioi zero_le_one)) (fun t _ => ?_) measurableSet_Ioi
  change 725760 / π * (t * Real.exp (-π * (u - 2) * t)) +
    -(725760 / π * (10 / (3 * π))) * Real.exp (-π * (u - 2) * t) =
      m₂₄ t * Real.exp (-π * u * t)
  rw [m₂₄, show -π * (u - 2) * t = 2 * π * t + -π * u * t by ring, Real.exp_add]
  ring

/-! ### The Laplace transform of the main term on `(0, 1]` -/

/-- Derivative of `t ↦ -((αt + β)/c + α/c²) e^{-ct}`. -/
private lemma hasDerivAt_affine_mul_exp {c : ℝ} (hc : c ≠ 0) (α β t : ℝ) :
    HasDerivAt (fun t : ℝ => -((α * t + β) / c + α / c ^ 2) * Real.exp (-(c * t)))
      ((α * t + β) * Real.exp (-(c * t))) t := by
  have h1 : HasDerivAt (fun t : ℝ => -((α * t + β) / c + α / c ^ 2)) (-(α * 1 / c)) t :=
    ((((hasDerivAt_id' t).const_mul α).add_const β).div_const c).add_const (α / c ^ 2) |>.neg
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(c * t))) (Real.exp (-(c * t)) * -(c * 1)) t :=
    ((hasDerivAt_id' t).const_mul c).neg.exp
  exact (h1.mul h2).congr_deriv (by field_simp; ring)

/-- For `u ≠ 2`, the Laplace transform of `m₂₄` on `(0, 1]`, in closed form. -/
private lemma integral_m₂₄_Ioc {u : ℝ} (hu2 : u ≠ 2) :
    ∫ t in Ioc (0 : ℝ) 1, m₂₄ t * Real.exp (-π * u * t) =
      -(725760 / π * (10 / (3 * π))) / (π * (u - 2)) + 725760 / π / (π * (u - 2)) ^ 2 -
        ((725760 / π + -(725760 / π * (10 / (3 * π)))) / (π * (u - 2)) +
          725760 / π / (π * (u - 2)) ^ 2) * Real.exp (-π * (u - 2)) := by
  have hc : π * (u - 2) ≠ 0 := mul_ne_zero pi_ne_zero (sub_ne_zero.2 hu2)
  have hint : ∀ t : ℝ, m₂₄ t * Real.exp (-π * u * t) =
      (725760 / π * t + -(725760 / π * (10 / (3 * π)))) * Real.exp (-(π * (u - 2) * t)) :=
    fun t => by
      rw [m₂₄, show -(π * (u - 2) * t) = 2 * π * t + -π * u * t by ring, Real.exp_add]
      ring
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_congr (fun t _ => hint t),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_affine_mul_exp hc (725760 / π) (-(725760 / π * (10 / (3 * π)))) t)
      ((by fun_prop : Continuous fun t : ℝ => (725760 / π * t + -(725760 / π * (10 / (3 * π)))) *
        Real.exp (-(π * (u - 2) * t))).intervalIntegrable 0 1)]
  simp only [mul_zero, mul_one, neg_zero, Real.exp_zero, zero_add, neg_mul]
  ring

/-! ### The split representation -/

/-- The rational function `p̃(u)` of `pTilde₂₄` as a real function. -/
private def pTildeReal (u : ℝ) : ℝ :=
  -864 / (π ^ 3 * (u - 4)) + 725760 / (π ^ 3 * (u - 2) ^ 2) - 2218752 / (π ^ 3 * (u - 2)) +
    113218560 / (π ^ 3 * u ^ 2) - 223140096 / (π ^ 3 * u)

/-- The rational function of `ψITilde₂₄` as a real function. -/
private def ψITildeReal (u : ℝ) : ℝ :=
  2 / (π * (u - 4)) - 464 / (π * (u - 2)) + 172128 / (π * u)

/-- The exact identity behind the split representation: the rational parts cancel, and the
exponential part is the closed form of [CKMRV, p. 13]. -/
private lemma bracket_algebra {u : ℝ} (hu : 0 < u) (hu2 : u ≠ 2) (hu4 : u ≠ 4) (E : ℝ) :
    pTildeReal u + 432 / π ^ 2 * ψITildeReal u -
        (-(725760 / π * (10 / (3 * π))) / (π * (u - 2)) + 725760 / π / (π * (u - 2)) ^ 2 -
          ((725760 / π + -(725760 / π * (10 / (3 * π)))) / (π * (u - 2)) +
            725760 / π / (π * (u - 2)) ^ 2) * E) -
        (113218560 / π * (1 / (π * u) ^ 2) - 148780800 / π ^ 2 * (1 / (π * u))) =
      241920 * ((10 - 3 * π) * (2 - u) + 3) / (π ^ 3 * (u - 2) ^ 2) * E := by
  have hπ : π ≠ 0 := pi_ne_zero
  have h0 : u ≠ 0 := hu.ne'
  have h2 : u - 2 ≠ 0 := sub_ne_zero.2 hu2
  have h4 : u - 4 ≠ 0 := sub_ne_zero.2 hu4
  simp only [pTildeReal, ψITildeReal]
  field_simp
  ring

/-- Splitting `(0, ∞)` at `1`. -/
private lemma setIntegral_Ioi_zero_eq {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), f t = (∫ t in Ioc (0 : ℝ) 1, f t) + ∫ t in Ioi (1 : ℝ), f t := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hf.mono_set Ioc_subset_Ioi_self)
    (hf.mono_set (Ioi_subset_Ioi zero_le_one))]

/-- The real form of the split identity. -/
private lemma real_bracket {u : ℝ} (hu : 0 < u) (hu2 : u ≠ 2) (hu4 : u ≠ 4) :
    pTildeReal u + 432 / π ^ 2 * ψITildeReal u +
        ∫ t in Ioi (0 : ℝ), (B₂₄ t - m₂₄ t - lin₂₄ t) * Real.exp (-π * u * t) =
      (∫ t in Ioc (0 : ℝ) 1, B₂₄ t * Real.exp (-π * u * t)) +
        (∫ t in Ioi (1 : ℝ), (B₂₄ t - m₂₄ t) * Real.exp (-π * u * t)) +
        241920 * ((10 - 3 * π) * (2 - u) + 3) / (π ^ 3 * (u - 2) ^ 2) *
          Real.exp (-π * (u - 2)) := by
  have hF := integrableOn_B₂₄_sub_m₂₄ hu
  have hL := integrableOn_lin hu
  have hm : IntegrableOn (fun t : ℝ => m₂₄ t * Real.exp (-π * u * t)) (Ioc 0 1) :=
    (by unfold m₂₄; fun_prop :
      Continuous fun t : ℝ => m₂₄ t * Real.exp (-π * u * t)).integrableOn_Ioc
  have hBc : IntegrableOn (fun t : ℝ => B₂₄ t * Real.exp (-π * u * t)) (Ioc 0 1) :=
    IntegrableOn.congr_fun (Integrable.add (hF.mono_set Ioc_subset_Ioi_self) hm)
      (fun t _ => (by ring : (B₂₄ t - m₂₄ t) * Real.exp (-π * u * t) +
        m₂₄ t * Real.exp (-π * u * t) = B₂₄ t * Real.exp (-π * u * t))) measurableSet_Ioc
  have e1 : ∫ t in Ioi (0 : ℝ), (B₂₄ t - m₂₄ t - lin₂₄ t) * Real.exp (-π * u * t) =
      (∫ t in Ioi (0 : ℝ), (B₂₄ t - m₂₄ t) * Real.exp (-π * u * t)) -
        ∫ t in Ioi (0 : ℝ), lin₂₄ t * Real.exp (-π * u * t) := by
    rw [← integral_sub hF hL]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => (by ring :
      (B₂₄ t - m₂₄ t - lin₂₄ t) * Real.exp (-π * u * t) =
        (B₂₄ t - m₂₄ t) * Real.exp (-π * u * t) - lin₂₄ t * Real.exp (-π * u * t))
  have e3 : ∫ t in Ioc (0 : ℝ) 1, (B₂₄ t - m₂₄ t) * Real.exp (-π * u * t) =
      (∫ t in Ioc (0 : ℝ) 1, B₂₄ t * Real.exp (-π * u * t)) -
        ∫ t in Ioc (0 : ℝ) 1, m₂₄ t * Real.exp (-π * u * t) := by
    rw [← integral_sub hBc hm]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ => (by ring :
      (B₂₄ t - m₂₄ t) * Real.exp (-π * u * t) =
        B₂₄ t * Real.exp (-π * u * t) - m₂₄ t * Real.exp (-π * u * t))
  rw [e1, setIntegral_Ioi_zero_eq hF, e3, integral_lin hu, integral_m₂₄_Ioc hu2]
  linear_combination bracket_algebra hu hu2 hu4 (Real.exp (-π * (u - 2)))

/-- The complex form of the split identity, in terms of the brackets of the "another integral"
representations [CKMRV, (2.10), p. 10]. -/
private lemma bracket_eq {u : ℝ} (hu : 0 < u) (hu2 : u ≠ 2) (hu4 : u ≠ 4) :
    pTilde₂₄ u + (∫ t in Set.Ioi (0 : ℝ),
        ((t : ℂ) ^ 10 * φ₂₄'' (I / t) - p₂₄ t) * Real.exp (-π * u * t)) +
      ((432 / π ^ 2 : ℝ) : ℂ) * (ψITilde₂₄ u + ∫ t in Set.Ioi (0 : ℝ),
        (ψI₂₄' (I * t) - 2 * Real.exp (4 * π * t) + 464 * Real.exp (2 * π * t) - 172128) *
          Real.exp (-π * u * t)) =
      (((∫ t in Ioc (0 : ℝ) 1, B₂₄ t * Real.exp (-π * u * t)) +
        (∫ t in Ioi (1 : ℝ), (B₂₄ t - m₂₄ t) * Real.exp (-π * u * t)) +
        241920 * ((10 - 3 * π) * (2 - u) + 3) / (π ^ 3 * (u - 2) ^ 2) *
          Real.exp (-π * (u - 2)) : ℝ) : ℂ) := by
  have hA : IntegrableOn (fun t : ℝ => ((t : ℂ) ^ 10 * φ₂₄'' (I / t) - p₂₄ t) *
      (Real.exp (-π * u * t) : ℂ)) (Ioi 0) := aAnotherIntegrand₂₄_integrableOn hu.le
  have hB : IntegrableOn (fun t : ℝ => (ψI₂₄' (I * t) - 2 * Real.exp (4 * π * t) +
      464 * Real.exp (2 * π * t) - 172128) * (Real.exp (-π * u * t) : ℂ)) (Ioi 0) :=
    bAnotherIntegrand₂₄_integrableOn hu.le
  have hsum : (∫ t in Set.Ioi (0 : ℝ),
        ((t : ℂ) ^ 10 * φ₂₄'' (I / t) - p₂₄ t) * Real.exp (-π * u * t)) +
      ((432 / π ^ 2 : ℝ) : ℂ) * (∫ t in Set.Ioi (0 : ℝ),
        (ψI₂₄' (I * t) - 2 * Real.exp (4 * π * t) + 464 * Real.exp (2 * π * t) - 172128) *
          Real.exp (-π * u * t)) =
      ((∫ t in Ioi (0 : ℝ), (B₂₄ t - m₂₄ t - lin₂₄ t) * Real.exp (-π * u * t) : ℝ) : ℂ) := by
    rw [← integral_const_mul, ← integral_add hA (Integrable.const_mul hB _),
      ← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => kernel_eq ht u
  have hp : pTilde₂₄ u = ((pTildeReal u : ℝ) : ℂ) := by
    simp only [pTilde₂₄, pTildeReal]
    push_cast
    ring
  have hq : ψITilde₂₄ u = ((ψITildeReal u : ℝ) : ℂ) := by
    simp only [ψITilde₂₄, ψITildeReal]
    push_cast
    ring
  rw [← real_bracket hu hu2 hu4, Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_mul,
    ← hsum, hp, hq]
  ring

/-- The radial form of `fourier_f₂₄_apply_eq`. -/
private lemma fourier_f₂₄_radial_eq {u : ℝ} (hu : 0 < u) (hu2 : u ≠ 2) (hu4 : u ≠ 4) :
    (-((π : ℂ) * I) / 113218560) * a₂₄' u - (-I / (262080 * (π : ℂ))) * b₂₄' u =
      ((π / 28304640 * Real.sin (π * u / 2) ^ 2 *
        ((∫ t in Ioc (0 : ℝ) 1, B₂₄ t * Real.exp (-π * u * t)) +
          (∫ t in Ioi (1 : ℝ), (B₂₄ t - m₂₄ t) * Real.exp (-π * u * t)) +
          241920 * ((10 - 3 * π) * (2 - u) + 3) / (π ^ 3 * (u - 2) ^ 2) *
            Real.exp (-π * (u - 2))) : ℝ) : ℂ) := by
  rw [a₂₄Radial_eq_another_integral hu hu2 hu4, b₂₄Radial_eq_another_integral hu hu2 hu4,
    Complex.ofReal_mul, ← bracket_eq hu hu2 hu4]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
  linear_combination
    ((Real.sin (π * u / 2) : ℂ) ^ 2 * (pTilde₂₄ u + ∫ t in Set.Ioi (0 : ℝ),
        ((t : ℂ) ^ 10 * φ₂₄'' (I / t) - p₂₄ t) * Real.exp (-π * u * t))) *
      coeff_a₂₄_mul_four_I -
    ((Real.sin (π * u / 2) : ℂ) ^ 2 * (ψITilde₂₄ u + ∫ t in Set.Ioi (0 : ℝ),
        (ψI₂₄' (I * t) - 2 * Real.exp (4 * π * t) + 464 * Real.exp (2 * π * t) - 172128) *
          Real.exp (-π * u * t))) * coeff_b₂₄_mul_neg_four_I

/-- [CKMRV, pp. 12–13] For $x \in \mathbb{R}^{24}$ with $u = \lVert x\rVert^2 > 0$, $u \ne 2$ and
$u \ne 4$,

$$(\mathcal{F} f_{24})(x) = \frac{\pi}{28304640} \sin^2\!\left(\frac{\pi u}{2}\right)
\left(\int_0^1 B_{24}(t)\, e^{-\pi u t}\, dt
+ \int_1^\infty \big(B_{24}(t) - m_{24}(t)\big) e^{-\pi u t}\, dt
+ \frac{241920\,\big((10 - 3\pi)(2 - u) + 3\big)}{\pi^3 (u - 2)^2}\, e^{-\pi(u-2)}\right).$$

Here $B_{24}$ (`B₂₄`) and $m_{24}$ (`m₂₄`) are $28304640/\pi$ times the kernel $B$ of
[CKMRV, (4.3)] and its main term. -/
public theorem fourier_f₂₄_apply_eq {x : ℝ²⁴} (hx : 0 < ‖x‖ ^ 2) (hx2 : ‖x‖ ^ 2 ≠ 2)
    (hx4 : ‖x‖ ^ 2 ≠ 4) :
    𝓕 f₂₄ x = ((π / 28304640 * Real.sin (π * ‖x‖ ^ 2 / 2) ^ 2 *
      ((∫ t in Ioc (0 : ℝ) 1, B₂₄ t * Real.exp (-π * ‖x‖ ^ 2 * t)) +
        (∫ t in Ioi (1 : ℝ), (B₂₄ t - m₂₄ t) * Real.exp (-π * ‖x‖ ^ 2 * t)) +
        241920 * ((10 - 3 * π) * (2 - ‖x‖ ^ 2) + 3) / (π ^ 3 * (‖x‖ ^ 2 - 2) ^ 2) *
          Real.exp (-π * (‖x‖ ^ 2 - 2))) : ℝ) : ℂ) := by
  rw [fourier_f₂₄]
  simp only [sub_apply, smul_apply, smul_eq_mul, a₂₄_apply, b₂₄_apply]
  exact fourier_f₂₄_radial_eq hx hx2 hx4

/-! ### The sign -/

/-- The bracket of the split representation is nonnegative for `u > 0`, `u ≠ 2`. -/
private lemma bracket_nonneg {u : ℝ} (hu : 0 < u) (hu2 : u ≠ 2) :
    0 ≤ (∫ t in Ioc (0 : ℝ) 1, B₂₄ t * Real.exp (-π * u * t)) +
      (∫ t in Ioi (1 : ℝ), (B₂₄ t - m₂₄ t) * Real.exp (-π * u * t)) +
      241920 * ((10 - 3 * π) * (2 - u) + 3) / (π ^ 3 * (u - 2) ^ 2) * Real.exp (-π * (u - 2)) := by
  have h0 : 0 ≤ ∫ t in Ioc (0 : ℝ) 1, B₂₄ t * Real.exp (-π * u * t) :=
    setIntegral_nonneg measurableSet_Ioc fun t ht =>
      mul_nonneg (B₂₄_pos (mem_Ioc.1 ht).1).le (Real.exp_pos _).le
  rcases lt_or_gt_of_ne hu2 with h | h
  · have h1 : 0 ≤ ∫ t in Ioi (1 : ℝ), (B₂₄ t - m₂₄ t) * Real.exp (-π * u * t) :=
      setIntegral_nonneg measurableSet_Ioi fun t (ht : 1 < t) =>
        mul_nonneg (sub_nonneg.2 (m₂₄_lt_B₂₄ ht.le).le) (Real.exp_pos _).le
    have h10 : 0 ≤ 10 - 3 * π := by linarith [Real.pi_lt_d2]
    have hnum : 0 ≤ (10 - 3 * π) * (2 - u) + 3 := by
      nlinarith [mul_nonneg h10 (by linarith : (0 : ℝ) ≤ 2 - u)]
    have h2 : 0 ≤ 241920 * ((10 - 3 * π) * (2 - u) + 3) / (π ^ 3 * (u - 2) ^ 2) *
        Real.exp (-π * (u - 2)) :=
      mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hnum) (by positivity))
        (Real.exp_pos _).le
    exact add_nonneg (add_nonneg h0 h1) h2
  · have hF : IntegrableOn (fun t : ℝ => (B₂₄ t - m₂₄ t) * Real.exp (-π * u * t)) (Ioi 1) :=
      (integrableOn_B₂₄_sub_m₂₄ hu).mono_set (Ioi_subset_Ioi zero_le_one)
    have hpt : ∀ t : ℝ, 1 < t →
        0 ≤ (B₂₄ t - m₂₄ t) * Real.exp (-π * u * t) + m₂₄ t * Real.exp (-π * u * t) :=
      fun t ht => by
        rw [← add_mul, sub_add_cancel]
        exact mul_nonneg (B₂₄_pos (by linarith)).le (Real.exp_pos _).le
    rw [← integral_m₂₄_Ioi h, add_assoc, ← integral_add hF (integrableOn_m₂₄ h)]
    exact add_nonneg h0 (setIntegral_nonneg measurableSet_Ioi fun t ht => hpt t ht)

/-- The sign condition for `‖x‖² ∉ {0, 2, 4}`. -/
private lemma re_fourier_f₂₄_nonneg_of {x : ℝ²⁴} (hx : 0 < ‖x‖ ^ 2) (hx2 : ‖x‖ ^ 2 ≠ 2)
    (hx4 : ‖x‖ ^ 2 ≠ 4) : 0 ≤ (𝓕 f₂₄ x).re := by
  rw [fourier_f₂₄_apply_eq hx hx2 hx4, Complex.ofReal_re]
  exact mul_nonneg (by positivity) (bracket_nonneg hx hx2)

/-- [CKMRV, §4] The magic function satisfies the second Cohn–Elkies sign condition:
$\operatorname{Re} (\mathcal{F} f_{24})(x) \ge 0$ for every $x \in \mathbb{R}^{24}$. -/
public theorem re_fourier_f₂₄_nonneg (x : ℝ²⁴) : 0 ≤ (𝓕 f₂₄ x).re := by
  by_cases hx : x = 0
  · subst hx
    rw [fourier_f₂₄_zero]
    simp
  have hx0 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
  by_cases h : ‖x‖ ^ 2 = 2 ∨ ‖x‖ ^ 2 = 4
  · have hcont : Continuous fun v : ℝ => (𝓕 f₂₄ (v • x)).re :=
      Complex.continuous_re.comp ((SchwartzMap.continuous (𝓕 f₂₄)).comp
        (continuous_id.smul continuous_const))
    have hlim : Tendsto (fun v : ℝ => (𝓕 f₂₄ (v • x)).re) (𝓝[>] 1) (𝓝 (𝓕 f₂₄ x).re) := by
      have h' := hcont.tendsto 1
      rw [one_smul] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 11 / 10 by norm_num)] with v hv
    have hv1 := hv.1
    have hv2 := hv.2
    have hsq1 : 1 < v ^ 2 := by nlinarith
    have hsq2 : v ^ 2 < 121 / 100 := by nlinarith
    have hnorm : ‖v • x‖ ^ 2 = v ^ 2 * ‖x‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), mul_pow]
    rcases h with h | h
    · refine re_fourier_f₂₄_nonneg_of ?_ ?_ ?_ <;> rw [hnorm, h]
      · linarith
      · exact (by linarith : (2 : ℝ) < v ^ 2 * 2).ne'
      · exact (by linarith : v ^ 2 * 2 < 4).ne
    · refine re_fourier_f₂₄_nonneg_of ?_ ?_ ?_ <;> rw [hnorm, h]
      · linarith
      · exact (by linarith : (2 : ℝ) < v ^ 2 * 4).ne'
      · exact (by linarith : (4 : ℝ) < v ^ 2 * 4).ne'
  · obtain ⟨h2, h4⟩ := not_or.1 h
    exact re_fourier_f₂₄_nonneg_of hx0 h2 h4

end

end MathlibExt.Geometry.SpherePacking.Dim24
