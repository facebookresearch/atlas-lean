/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
import MathlibExt.Analysis.InnerProductSpace.NormDerivative
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Potential and field of an electric dipole

For positive permittivity `ε₀` and a nonzero dipole moment `p` in `ℝ³`, the two-charge potential
converges pointwise at every `r ≠ 0` to the dipole potential
`φdip r = ⟪p, r⟫ / (4 * π * ε₀ * ‖r‖ ^ 3)` as the positive separation tends to zero.
Away from the origin, `φdip r` is `-(1 / (4 * π * ε₀))` times the derivative of `1 / ‖·‖`
in the direction `p`, and its electric field `-∇ φdip r` is
`(1 / (4 * π * ε₀ * ‖r‖ ^ 3)) • ((3 * ⟪p, r̂⟫) • r̂ - p)`, with `r̂ = ‖r‖⁻¹ • r`.
Rationalizing the charge difference bounds
the far-field remainder for each fixed positive separation, uniformly over directions.
The axial error excludes uniform convergence on every punctured ball of positive radius.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Section 6-2, Eqs. (6.8), (6.13)–(6.15), and Section 6-4, Eq. (6.16).
-/

open Filter Topology Asymptotics

namespace MathlibExt.Physics

open Real

private lemma inverse_norm_gradient (r : EuclideanSpace ℝ (Fin 3)) (hr : r ≠ 0) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin 3) => 1 / ‖x‖)
      (-(1 / ‖r‖ ^ 3) • r) r := by
  have hn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert (hasDerivAt_inv hn).comp_hasFDerivAt r
    (MathlibExt.Analysis.InnerProductSpace.NormDerivative.hasFDerivAt_norm
      (K := ℝ) hr) using 1
  · simp only [one_div, Function.comp_def]
  · ext v
    simp [InnerProductSpace.toDual_apply_apply,
      MathlibExt.Analysis.InnerProductSpace.NormDerivative.reInnerSL_apply,
      smul_eq_mul]
    field_simp

private lemma dipole_gradient (C : ℝ) (hC : C ≠ 0)
    (p r : EuclideanSpace ℝ (Fin 3)) (hr : r ≠ 0) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin 3) => inner ℝ p x / (C * ‖x‖ ^ 3))
      ((1 / (C * ‖r‖ ^ 3)) • p -
        (3 * inner ℝ p r / (C * ‖r‖ ^ 5)) • r) r := by
  have hn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have hnorm := MathlibExt.Analysis.InnerProductSpace.NormDerivative.hasFDerivAt_norm
    (K := ℝ) hr
  apply hasGradientAt_iff_hasFDerivAt.mpr
  have hinv := (hasDerivAt_inv (mul_ne_zero hC (pow_ne_zero 3 hn))).comp_hasFDerivAt r
    ((hnorm.pow 3).const_mul C)
  convert (innerSL ℝ p).hasFDerivAt.mul hinv using 1
  · ext x
    rfl
  · ext v
    simp [InnerProductSpace.toDual_apply_apply,
      MathlibExt.Analysis.InnerProductSpace.NormDerivative.reInnerSL_apply,
      smul_eq_mul]
    field_simp
    ring

private lemma charge_rationalized (p e r : EuclideanSpace ℝ (Fin 3))
    (hpe : p = ‖p‖ • e) (d C : ℝ) (hd : d ≠ 0)
    (hA : ‖r - (d / 2) • e‖ ≠ 0) (hB : ‖r + (d / 2) • e‖ ≠ 0) :
    ‖p‖ / d / C * (1 / ‖r - (d / 2) • e‖ - 1 / ‖r + (d / 2) • e‖) =
      2 * inner ℝ p r /
        (C * (‖r - (d / 2) • e‖ * ‖r + (d / 2) • e‖ *
          (‖r - (d / 2) • e‖ + ‖r + (d / 2) • e‖))) := by
  have hsum : ‖r - (d / 2) • e‖ + ‖r + (d / 2) • e‖ ≠ 0 := by
    have := norm_nonneg (r + (d / 2) • e)
    have := (norm_nonneg (r - (d / 2) • e)).lt_of_ne' hA
    positivity
  have hsq : ‖r + (d / 2) • e‖ ^ 2 - ‖r - (d / 2) • e‖ ^ 2 =
      2 * d * inner ℝ e r := by
    rw [norm_add_sq_real, norm_sub_sq_real, inner_smul_right]
    rw [real_inner_comm r e]
    ring
  have hinner : inner ℝ p r = ‖p‖ * inner ℝ e r := by
    conv_lhs => rw [hpe, inner_smul_left]
    simp
  by_cases hC : C = 0
  · simp [hC]
  · rw [hinner]
    field_simp
    nlinarith [congrArg (fun x : ℝ => ‖p‖ * x) hsq]

private lemma far_denominator_bound (A B R a u : ℝ) (hR : 0 < R)
    (hfar : 2 * a ≤ R) (hA : R - a ≤ A) (hB : R - a ≤ B)
    (hAu : A ≤ R + a) (hBu : B ≤ R + a)
    (hAsq : A ^ 2 = R ^ 2 - 2 * a * u + a ^ 2)
    (hBsq : B ^ 2 = R ^ 2 + 2 * a * u + a ^ 2) (hu : |u| ≤ R) :
    |2 / (A * B * (A + B)) - 1 / R ^ 3| ≤ 40 * a ^ 2 / R ^ 5 := by
  have hAp : 0 < A := by linarith
  have hBp : 0 < B := by linarith
  have hABp : 0 < A * B := mul_pos hAp hBp
  have hSp : 0 < A + B := add_pos hAp hBp
  have hSlo : R ≤ A + B := by linarith
  have hSup : A + B ≤ 3 * R := by linarith
  have hABlo : R ^ 2 ≤ 4 * (A * B) := by
    have ha' : R / 2 ≤ A := by linarith
    have hb' : R / 2 ≤ B := by linarith
    have := mul_le_mul ha' hb' (by positivity) (le_of_lt hAp)
    nlinarith only [this]
  have hu2 : u ^ 2 ≤ R ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg u) hu
    simpa only [sq_abs, ← sq] using this
  have hquad : (A * B) ^ 2 = (R ^ 2 + a ^ 2) ^ 2 - 4 * a ^ 2 * u ^ 2 := by
    calc (A * B) ^ 2 = A ^ 2 * B ^ 2 := by ring
      _ = (R ^ 2 + a ^ 2) ^ 2 - 4 * a ^ 2 * u ^ 2 := by rw [hAsq, hBsq]; ring
  have hquadlo : R ^ 4 - 2 * a ^ 2 * R ^ 2 ≤ (A * B) ^ 2 := by
    have := mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hu2)
    nlinarith only [hquad, this, sq_nonneg (a ^ 2)]
  have hABupper : A * B ≤ R ^ 2 + a ^ 2 := by
    nlinarith only [hAsq, hBsq, sq_nonneg (A - B)]
  have hABlower : R ^ 2 - 2 * a ^ 2 ≤ A * B := by
    by_contra h
    have hh : 0 < R ^ 2 - 2 * a ^ 2 - A * B := by linarith
    have hmul := mul_pos hh (by positivity : 0 < A * B + R ^ 2)
    have hnonneg := mul_nonneg (sq_nonneg a) (le_of_lt hABp)
    nlinarith only [hquadlo, hmul, hnonneg]
  have hABabs : |A * B - R ^ 2| ≤ 2 * a ^ 2 := by
    apply abs_le.mpr
    constructor <;> nlinarith only [hABlower, hABupper, sq_nonneg a]
  have hSsq : (A + B) ^ 2 = 2 * R ^ 2 + 2 * a ^ 2 + 2 * (A * B) := by
    nlinarith only [hAsq, hBsq]
  have hSabs : |A + B - 2 * R| * R ≤ 4 * a ^ 2 := by
    calc |A + B - 2 * R| * R ≤ |A + B - 2 * R| * (A + B + 2 * R) := by
           gcongr
           linarith
      _ = |(A + B) ^ 2 - 4 * R ^ 2| := by
           rw [← abs_of_pos (by positivity : 0 < A + B + 2 * R), ← abs_mul]
           congr 1
           ring
      _ ≤ 4 * a ^ 2 := by
           apply abs_le.mpr
           constructor <;> nlinarith only [hSsq, hABlower, hABupper, sq_nonneg a]
  have hnum : |A * B * (A + B) - 2 * R ^ 3| ≤ 10 * a ^ 2 * R := by
    calc |A * B * (A + B) - 2 * R ^ 3| =
        |(A * B - R ^ 2) * (A + B) + R ^ 2 * (A + B - 2 * R)| := by
          congr 1
          ring
      _ ≤ |(A * B - R ^ 2) * (A + B)| + |R ^ 2 * (A + B - 2 * R)| := abs_add_le _ _
      _ = |A * B - R ^ 2| * (A + B) + R * (|A + B - 2 * R| * R) := by
          rw [abs_mul, abs_mul, abs_of_pos hSp, abs_of_nonneg (sq_nonneg R)]
          ring
      _ ≤ (2 * a ^ 2) * (3 * R) + R * (4 * a ^ 2) := by gcongr
      _ = 10 * a ^ 2 * R := by ring
  have hden : R ^ 6 ≤ 4 * (A * B * (A + B) * R ^ 3) := by
    calc R ^ 6 = R ^ 2 * R * R ^ 3 := by ring
      _ ≤ (4 * (A * B)) * (A + B) * R ^ 3 := by gcongr
      _ = 4 * (A * B * (A + B) * R ^ 3) := by ring
  have heq : 2 / (A * B * (A + B)) - 1 / R ^ 3 =
      -(A * B * (A + B) - 2 * R ^ 3) / (A * B * (A + B) * R ^ 3) := by
    field_simp
    ring
  rw [heq, abs_div, abs_neg,
    abs_of_pos (by positivity : 0 < A * B * (A + B) * R ^ 3)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hn := mul_le_mul_of_nonneg_right hnum (by positivity : 0 ≤ R ^ 5)
  have hd := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 10 * a ^ 2)
  nlinarith only [hn, hd]

private lemma far_potential_bound (p e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1)
    (hpe : p = ‖p‖ • e) (C d : ℝ) (hC : 0 < C) (hd : 0 < d)
    (r : EuclideanSpace ℝ (Fin 3)) (hfar : d ≤ ‖r‖) (hR : 0 < ‖r‖) :
    |‖p‖ / d / C * (1 / ‖r - (d / 2) • e‖ - 1 / ‖r + (d / 2) • e‖) -
      inner ℝ p r / (C * ‖r‖ ^ 3)| ≤ (40 * ‖p‖ * (d / 2) ^ 2 / C) / ‖r‖ ^ 4 := by
  let a := d / 2
  let A := ‖r - a • e‖
  let B := ‖r + a • e‖
  let R := ‖r‖
  let u := inner ℝ r e
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have haR : 2 * a ≤ R := by dsimp [a, R]; linarith
  have hnorma : ‖a • e‖ = a := by simp [norm_smul, he, abs_of_nonneg ha]
  have hA : R - a ≤ A := by
    simpa only [hnorma] using norm_sub_norm_le r (a • e)
  have hB : R - a ≤ B := by
    simpa only [norm_neg, hnorma, sub_neg_eq_add] using norm_sub_norm_le r (-(a • e))
  have hAu : A ≤ R + a := by simpa only [hnorma] using norm_sub_le r (a • e)
  have hBu : B ≤ R + a := by simpa only [hnorma] using norm_add_le r (a • e)
  have hAp : 0 < A := by dsimp [R] at haR hA; linarith
  have hBp : 0 < B := by dsimp [R] at haR hB; linarith
  have hAsq : A ^ 2 = R ^ 2 - 2 * a * u + a ^ 2 := by
    dsimp only [A, R, u]
    rw [norm_sub_sq_real, inner_smul_right, hnorma]
    ring
  have hBsq : B ^ 2 = R ^ 2 + 2 * a * u + a ^ 2 := by
    dsimp only [B, R, u]
    rw [norm_add_sq_real, inner_smul_right, hnorma]
    ring
  have hu : |u| ≤ R := by simpa only [he, mul_one] using abs_real_inner_le_norm r e
  have hb := far_denominator_bound A B R a u hR haR hA hB hAu hBu hAsq hBsq hu
  have hrational := charge_rationalized p e r hpe d C (ne_of_gt hd)
    (ne_of_gt hAp) (ne_of_gt hBp)
  change ‖p‖ / d / C * (1 / A - 1 / B) =
    2 * inner ℝ p r / (C * (A * B * (A + B))) at hrational
  have heq : ‖p‖ / d / C * (1 / A - 1 / B) - inner ℝ p r / (C * R ^ 3) =
      (inner ℝ p r / C) * (2 / (A * B * (A + B)) - 1 / R ^ 3) := by
    rw [hrational]
    field_simp
  change |‖p‖ / d / C * (1 / A - 1 / B) - inner ℝ p r / (C * R ^ 3)| ≤
    (40 * ‖p‖ * a ^ 2 / C) / R ^ 4
  rw [heq, abs_mul, abs_div, abs_of_pos hC]
  have hip : |inner ℝ p r| ≤ ‖p‖ * R := abs_real_inner_le_norm p r
  calc |inner ℝ p r| / C * |2 / (A * B * (A + B)) - 1 / R ^ 3| ≤
      (‖p‖ * R / C) * (40 * a ^ 2 / R ^ 5) := by gcongr
    _ = (40 * ‖p‖ * a ^ 2 / C) / R ^ 4 := by field_simp

private lemma axial_error (p e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1)
    (hpe : p = ‖p‖ • e) (C d : ℝ) (hC : C ≠ 0) (hd : 0 < d) :
    ‖p‖ / d / C *
        (1 / ‖d • e - (d / 2) • e‖ - 1 / ‖d • e + (d / 2) • e‖) -
      inner ℝ p (d • e) / (C * ‖d • e‖ ^ 3) = ‖p‖ / (3 * C * d ^ 2) := by
  have hnorm : ‖d • e‖ = d := by simp [norm_smul, he, abs_of_pos hd]
  have hminus : ‖d • e - (d / 2) • e‖ = d / 2 := by
    rw [← sub_smul, norm_smul, he, Real.norm_eq_abs, mul_one,
      abs_of_nonneg (by linarith : 0 ≤ d - d / 2)]
    ring
  have hplus : ‖d • e + (d / 2) • e‖ = 3 * d / 2 := by
    rw [← add_smul, norm_smul, he, Real.norm_eq_abs, mul_one,
      abs_of_nonneg (by linarith : 0 ≤ d + d / 2)]
    ring
  have hinner : inner ℝ p (d • e) = d * ‖p‖ := by
    rw [inner_smul_right]
    conv_lhs => rw [hpe, inner_smul_left]
    simp [he]
  rw [hnorm, hminus, hplus, hinner]
  field_simp
  ring

/-- Work in `ℝ³` with the Euclidean structure, let `ε₀ > 0` and let `p ≠ 0` be a dipole moment, with
`e = ‖p‖⁻¹ • p`. For `d > 0` put charges `qd = ‖p‖ / d` at `(d / 2) • e` and `-qd` at
`-(d / 2) • e`,
with potential
`φd d r = qd / (4 * π * ε₀) * (1 / ‖r - (d / 2) • e‖ - 1 / ‖r + (d / 2) • e‖)`, and let
`φdip r = p ⬝ r / (4 * π * ε₀ * ‖r‖ ^ 3)` (inner product). Then:

1. for every `r ≠ 0`, `φd d r → φdip r` as `d → 0⁺`;
2. `φdip r = -(1 / (4 * π * ε₀)) * (the derivative of r ↦ 1 / ‖r‖ at r, applied to p)` for `r ≠ 0`
   (that is, `-(1 / (4 * π * ε₀)) * ⟪p, ∇ (1 / ‖·‖) r⟫`);
3. for `r ≠ 0` the field `-∇ φdip r` equals
   `(1 / (4 * π * ε₀ * ‖r‖ ^ 3)) • ((3 * ⟪p, r̂⟫) • r̂ - p)`, with `r̂ = ‖r‖⁻¹ • r`;
4. for fixed `d > 0`, `φd d r - φdip r = O (1 / ‖r‖ ^ 4)` as `‖r‖ → ∞`;
5. the convergence in 1 is not uniform near the origin, where `φdip` is singular: for every `ρ > 0`,
   `φd d` does not converge to `φdip` uniformly on `{r | 0 < ‖r‖ < ρ}` as `d → 0⁺`.

Not stated: how the implied constant in 4 varies with `d`; the page's remark that it is of order
`qd * d ^ 3` is an explanatory estimate. For 5, at `r = d • e` the error is
`‖p‖ / (12 * π * ε₀ * d ^ 2)`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Section 6-2, Eqs. (6.8), (6.13)–(6.15), and Section 6-4, Eq. (6.16). -/
public theorem electricDipole_potential_and_field {ε₀ : ℝ} (hε : 0 < ε₀)
    (p : EuclideanSpace ℝ (Fin 3)) (hp : p ≠ 0) :
    let e : EuclideanSpace ℝ (Fin 3) := ‖p‖⁻¹ • p
    let φd : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun d r =>
      ‖p‖ / d / (4 * π * ε₀) * (1 / ‖r - (d / 2) • e‖ - 1 / ‖r + (d / 2) • e‖)
    let φdip : EuclideanSpace ℝ (Fin 3) → ℝ := fun r => inner ℝ p r / (4 * π * ε₀ * ‖r‖ ^ 3)
    (∀ r : EuclideanSpace ℝ (Fin 3), r ≠ 0 → Tendsto (fun d => φd d r) (𝓝[>] 0) (𝓝 (φdip r))) ∧
    (∀ r : EuclideanSpace ℝ (Fin 3), r ≠ 0 →
      φdip r = -(1 / (4 * π * ε₀)) *
        inner ℝ p (gradient (fun x : EuclideanSpace ℝ (Fin 3) => 1 / ‖x‖) r)) ∧
    (∀ r : EuclideanSpace ℝ (Fin 3), r ≠ 0 →
      -gradient φdip r = (1 / (4 * π * ε₀ * ‖r‖ ^ 3)) •
        ((3 * inner ℝ p (‖r‖⁻¹ • r)) • (‖r‖⁻¹ • r) - p)) ∧
    (∀ d : ℝ, 0 < d →
      (fun r => φd d r - φdip r) =O[comap (fun r : EuclideanSpace ℝ (Fin 3) => ‖r‖) atTop]
        fun r => 1 / ‖r‖ ^ 4) ∧
    ∀ ρ : ℝ, 0 < ρ →
      ¬ TendstoUniformlyOn φd φdip (𝓝[>] 0) {r | 0 < ‖r‖ ∧ ‖r‖ < ρ}
    := by
  let e : EuclideanSpace ℝ (Fin 3) := ‖p‖⁻¹ • p
  let C : ℝ := 4 * π * ε₀
  have hpn : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have he : ‖e‖ = 1 := by
    simp [e, norm_smul, norm_inv, hpn]
  have hpe : p = ‖p‖ • e := by
    simp [e, smul_smul, hpn]
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hC : C ≠ 0 := ne_of_gt hCpos
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have hn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
    have hA : Tendsto (fun d : ℝ => ‖r - (d / 2) • e‖) (𝓝[>] 0) (𝓝 ‖r‖) := by
      have h : ContinuousAt (fun d : ℝ => ‖r - (d / 2) • e‖) 0 := by fun_prop
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    have hB : Tendsto (fun d : ℝ => ‖r + (d / 2) • e‖) (𝓝[>] 0) (𝓝 ‖r‖) := by
      have h : ContinuousAt (fun d : ℝ => ‖r + (d / 2) • e‖) 0 := by fun_prop
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun d : ℝ => 2 * inner ℝ p r /
        (C * (‖r - (d / 2) • e‖ * ‖r + (d / 2) • e‖ *
          (‖r - (d / 2) • e‖ + ‖r + (d / 2) • e‖))))
        (𝓝[>] 0) (𝓝 (inner ℝ p r / (C * ‖r‖ ^ 3))) := by
      convert tendsto_const_nhds.div
        (tendsto_const_nhds.mul ((hA.mul hB).mul (hA.add hB)))
        (mul_ne_zero hC (mul_ne_zero (mul_ne_zero hn hn) (by simpa using hn))) using 1
      congr 1
      field_simp
      ring
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin, hA.eventually (eventually_ne_nhds hn),
      hB.eventually (eventually_ne_nhds hn)] with d hd hAd hBd
    exact (charge_rationalized p e r hpe d C (ne_of_gt hd) hAd hBd).symm
  · intro r hr
    rw [(inverse_norm_gradient r hr).gradient]
    simp only [inner_smul_right]
    ring
  · intro r hr
    rw [(dipole_gradient C hC p r hr).gradient]
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).injective
    ext v
    simp [inner_smul_right, smul_eq_mul]
    field_simp
    ring
  · intro d hd
    refine Asymptotics.IsBigO.of_bound (40 * ‖p‖ * (d / 2) ^ 2 / C) ?_
    have hfar : ∀ᶠ r : EuclideanSpace ℝ (Fin 3) in
        comap (fun r : EuclideanSpace ℝ (Fin 3) => ‖r‖) atTop, max d 1 ≤ ‖r‖ :=
      tendsto_comap.eventually (eventually_ge_atTop (max d 1))
    filter_upwards [hfar] with r hr
    have hdR : d ≤ ‖r‖ := le_trans (le_max_left d 1) hr
    have hR : 0 < ‖r‖ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right d 1) hr)
    have hb := far_potential_bound p e he hpe C d hCpos hd r hdR hR
    change |‖p‖ / d / C * (1 / ‖r - (d / 2) • e‖ - 1 / ‖r + (d / 2) • e‖) -
      inner ℝ p r / (C * ‖r‖ ^ 3)| ≤
      (40 * ‖p‖ * (d / 2) ^ 2 / C) * |1 / ‖r‖ ^ 4|
    rw [abs_of_pos (by positivity : 0 < 1 / ‖r‖ ^ 4)]
    simpa only [div_eq_mul_inv, one_mul] using hb
  · intro ρ hρ huni
    have hu := (Metric.tendstoUniformlyOn_iff.mp huni) 1 zero_lt_one
    have hsmall : ∀ᶠ d : ℝ in 𝓝[>] 0,
        3 * C * d ^ 2 < ‖p‖ := by
      have hlim : Tendsto (fun d : ℝ => 3 * C * d ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have h : ContinuousAt (fun d : ℝ => 3 * C * d ^ 2) 0 := by fun_prop
        simpa using h.tendsto.mono_left nhdsWithin_le_nhds
      exact hlim.eventually (gt_mem_nhds (norm_pos_iff.mpr hp))
    have hρevent : ∀ᶠ d : ℝ in 𝓝[>] 0, d < ρ :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hρ)
    have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
    obtain ⟨d, hd, hbound, hdρ, hds⟩ :=
      (hpos.and (hu.and (hρevent.and hsmall))).exists
    have hnorm : ‖d • e‖ = d := by simp [norm_smul, he, abs_of_pos hd]
    have herr := axial_error p e he hpe C d hC hd
    have hbad : 1 < ‖p‖ / (3 * C * d ^ 2) :=
      (lt_div_iff₀ (by positivity)).mpr (by simpa using hds)
    have hb := hbound (d • e) (by change 0 < ‖d • e‖ ∧ ‖d • e‖ < ρ; rw [hnorm]; exact ⟨hd, hdρ⟩)
    rw [dist_eq_norm, Real.norm_eq_abs, ← abs_neg, neg_sub, herr,
      abs_of_pos (by positivity)] at hb
    exact (not_lt_of_ge hbad.le) hb

end MathlibExt.Physics
