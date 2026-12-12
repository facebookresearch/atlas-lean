/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`SpherePacking/ModularForms/FG/Positivity.lean`
(Sphere-Packing-Lean, https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean, at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef):
Copyright (c) the Sphere-Packing-Lean contributors; the source file carries no copyright line
or author list of its own.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

`SpherePacking/ModularForms/FG/Inequalities.lean`
(Sphere-Packing-Lean, https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean, at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef):
Copyright (c) the Sphere-Packing-Lean contributors; the source file carries no copyright line
or author list of its own.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Changes made: ported to Lean 4.36 and Mathlib v4.36.0, moved into the `MathlibExt` namespace,
and adapted the statements and proofs to this file and to the current Mathlib API.
-/

module

public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.Asymptotics
import MathlibExt.NumberTheory.ModularForms.SlashGenerators.Helpers
import MathlibExt.NumberTheory.ModularForms.ThetaConstants.LevelOneTwoIdentities

/-!
# The inequalities (59) and (60) for the 24-dimensional magic function

Let `F = F₂₄` and `G = G₂₄` be the holomorphic numerators of the kernels `φ = -F/Δ²` and
`ψ_S = -G/Δ²`. Cohn, Kumar, Miller, Radchenko and Viazovska need, for all `t > 0` [CKMRV, (4.1),
(4.4)], in the form of [Lee, (59), (60)]:

* `F(it) + (432/π²) G(it) > 0`,
* `F(it) - (432/π²) G(it) < 0`.

Following [Lee, §6], `F` and `G` are positive on the imaginary axis (the first by the anti-Serre
derivative lemma applied to [Lee, (62)]), which gives the first inequality. The Wronskian
`L₁,₀ = (D F) G - F (D G)` is positive by the anti-Serre derivative lemma applied to
[Lee, (66)] [Lee, Prop. 6.5], so `t ↦ F(it)/G(it)` is strictly decreasing; its limit as `t → 0⁺`
is `432/π²` [Lee, Prop. 6.4], which gives the second inequality.

## Main definitions

* `F₂₄Real`, `G₂₄Real`, `F₂₄divG₂₄Real`: `t ↦ F(it)`, `t ↦ G(it)` and their quotient, as real
  functions.

## Main statements

* `F₂₄_pos`, `G₂₄_pos`, `L₁₀₂₄_pos`: positivity on the imaginary axis.
* `F₂₄divG₂₄_strictAntiOn`: `t ↦ F(it)/G(it)` is strictly decreasing on `(0, ∞)`.
* `F₂₄divG₂₄_rightLimitAt_zero`: `F(it)/G(it) → 432/π²` as `t → 0⁺` [Lee, Prop. 6.4].
* `FG₂₄_inequality_1`, `FG₂₄_inequality_2`: [Lee, (59)] and [Lee, (60)].

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Section 4.
* [Lee] S. Lee, *Algebraic proof of modular form inequalities for optimal sphere packings*,
  arXiv:2406.14659, Section 6.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24
open ModularForm (E₄ E₆)
open Derivative
open EisensteinSeries

open MathlibExt.Discriminant MathlibExt.ImaginaryAxis MathlibExt.Quasimodular
  MathlibExt.SerreDerivative MathlibExt.SlashGenerators MathlibExt.ThetaConstants

open UpperHalfPlane hiding I
open Complex Filter Topology ModularGroup

open scoped Real ModularForm Manifold Derivative

noncomputable section

/-- The real function $t \mapsto \operatorname{Re} F_{24}(it)$, where $F_{24}$ is the
quasimodular form `F₂₄`; for $t \le 0$ its value is $0$. -/
@[expose] public def F₂₄Real (t : ℝ) : ℝ := (F₂₄.resToImagAxis t).re

/-- The real function $t \mapsto \operatorname{Re} G_{24}(it)$, where
$G_{24} = H_2^5 (2 H_2^2 + 7 H_2 H_4 + 7 H_4^2)$ is the modular form `G₂₄`; for $t \le 0$ its
value is $0$. -/
@[expose] public def G₂₄Real (t : ℝ) : ℝ := (G₂₄.resToImagAxis t).re

/-- The quotient $t \mapsto$ `F₂₄Real t / G₂₄Real t`, that is,
$\operatorname{Re} F_{24}(it) / \operatorname{Re} G_{24}(it)$ for $t > 0$ and $0$ for $t \le 0$
(with the convention $x/0 = 0$). -/
@[expose] public def F₂₄divG₂₄Real (t : ℝ) : ℝ := F₂₄Real t / G₂₄Real t

/-! ### Positivity of `F₂₄`, `G₂₄` and `L₁,₀` -/

/-- [Lee, Cor. 6.2] $F_{24}(it)$ is real and positive for every $t > 0$, where
$F_{24} = 49 E_2^2 E_4^3 - 25 E_2^2 E_6^2 - 48 E_2 E_4^2 E_6 - 25 E_4^4 + 49 E_4 E_6^2$. -/
public theorem F₂₄_pos : ResToImagAxis.Pos F₂₄ := by
  have hS : ResToImagAxis.Pos (serreDerivative ((14 : ℤ) : ℂ) F₂₄) := by
    have h : serreDerivative ((14 : ℤ) : ℂ) F₂₄ = (6706022400 : ℝ) • (X₆₁ * X₁₂₁) := by
      funext z
      rw [show ((14 : ℤ) : ℂ) = 14 by norm_num, serre_D_F₂₄_apply]
      simp only [Pi.smul_apply, Pi.mul_apply, Complex.real_smul]
      push_cast
      ring
    rw [h]
    exact (X₆₁_pos.mul X₁₂₁_pos).smul (by norm_num)
  exact antiSerreDerPos F₂₄_mdifferentiable hS F₂₄_eventuallyPos

/-- $G_{24}(it)$ is real and positive for every $t > 0$, where
$G_{24} = H_2^5 (2 H_2^2 + 7 H_2 H_4 + 7 H_4^2)$. -/
public theorem G₂₄_pos : ResToImagAxis.Pos G₂₄ := by
  have h2 := H₂_imag_axis_pos
  have h4 := H₄_imag_axis_pos
  have hG : G₂₄ = H₂ * H₂ * H₂ * H₂ * H₂ *
      ((2 : ℝ) • (H₂ * H₂) + (7 : ℝ) • (H₂ * H₄) + (7 : ℝ) • (H₄ * H₄)) := by
    funext z
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul, G₂₄]
    push_cast
    ring
  rw [hG]
  exact ((((h2.mul h2).mul h2).mul h2).mul h2).mul
    ((((h2.mul h2).smul (by norm_num)).add ((h2.mul h4).smul (by norm_num))).add
      ((h4.mul h4).smul (by norm_num)))

/-- [Lee, Prop. 6.5] $L_{1,0}(it)$ is real and positive for every $t > 0$, where
$L_{1,0} = (DF_{24})\,G_{24} - F_{24}\,(DG_{24})$ and $D = \frac{1}{2\pi i}\frac{d}{dz}$. -/
public theorem L₁₀₂₄_pos : ResToImagAxis.Pos L₁₀₂₄ := by
  have hS : ResToImagAxis.Pos (serreDerivative ((30 : ℤ) : ℂ) L₁₀₂₄) := by
    have h : serreDerivative ((30 : ℤ) : ℂ) L₁₀₂₄ = (5486745600 : ℝ) • (Δ * X₈₂ * G₂₄) := by
      rw [show ((30 : ℤ) : ℂ) = 30 by norm_num, serre_D_L₁₀₂₄]
      funext z
      simp only [Pi.smul_apply, Pi.mul_apply, Pi.ofNat_apply, Complex.real_smul]
      push_cast
      ring
    rw [h]
    exact ((Delta_imag_axis_pos.mul X₈₂_pos).mul G₂₄_pos).smul (by norm_num)
  exact antiSerreDerPos L₁₀₂₄_mdifferentiable hS L₁₀₂₄_eventuallyPos

/-! ### Monotonicity of `F₂₄ / G₂₄` -/

private lemma L₁₀₂₄_re_eq {t : ℝ} (ht : 0 < t) :
    (L₁₀₂₄.resToImagAxis t).re =
      ((D F₂₄).resToImagAxis t).re * G₂₄Real t - F₂₄Real t * ((D G₂₄).resToImagAxis t).re := by
  have hF := F₂₄_imag_axis_real t ht
  have hG := G₂₄_imag_axis_real t ht
  simp only [Function.resToImagAxis, ht, ↓reduceDIte] at hF hG
  simp only [F₂₄Real, G₂₄Real, Function.resToImagAxis, ht, ↓reduceDIte,
    L₁₀₂₄, Pi.sub_apply, Pi.mul_apply, Complex.sub_re, Complex.mul_re, hF, hG, mul_zero,
    sub_zero, zero_mul]

private lemma hasDerivAt_F₂₄divG₂₄Real {t : ℝ} (ht : 0 < t) :
    HasDerivAt F₂₄divG₂₄Real
      ((-2 * π * ((D F₂₄).resToImagAxis t).re * G₂₄Real t -
        F₂₄Real t * (-2 * π * ((D G₂₄).resToImagAxis t).re)) / G₂₄Real t ^ 2) t :=
  (hasDerivAt_re_resToImagAxis F₂₄ F₂₄_mdifferentiable t ht).div
    (hasDerivAt_re_resToImagAxis G₂₄ G₂₄_mdifferentiable t ht) (G₂₄_pos.2 t ht).ne'

private lemma deriv_F₂₄divG₂₄Real_neg {t : ℝ} (ht : 0 < t) : deriv F₂₄divG₂₄Real t < 0 := by
  have hGpos : 0 < G₂₄Real t := G₂₄_pos.2 t ht
  have hLpos : 0 < (L₁₀₂₄.resToImagAxis t).re := L₁₀₂₄_pos.2 t ht
  rw [(hasDerivAt_F₂₄divG₂₄Real ht).deriv]
  have hnum : -2 * π * ((D F₂₄).resToImagAxis t).re * G₂₄Real t -
      F₂₄Real t * (-2 * π * ((D G₂₄).resToImagAxis t).re) =
      -2 * π * (L₁₀₂₄.resToImagAxis t).re := by
    rw [L₁₀₂₄_re_eq ht]
    ring
  rw [hnum]
  exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) (pow_pos hGpos 2)

/-- The function $t \mapsto \operatorname{Re} F_{24}(it) / \operatorname{Re} G_{24}(it)$ is
strictly decreasing on $(0, \infty)$ [Lee, proof of (60)]. -/
public theorem F₂₄divG₂₄_strictAntiOn : StrictAntiOn F₂₄divG₂₄Real (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun t ht => (hasDerivAt_F₂₄divG₂₄Real ht).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]
  exact fun t ht => deriv_F₂₄divG₂₄Real_neg ht

/-! ### The limit of `F₂₄ / G₂₄` at `0` -/

/-- The `S`-transformation of `F₂₄` and `G₂₄` on the imaginary axis: for `t > 0`,
`F(i/t) / G(i/t)` equals `N(t) / D(t)` with
`N(t) = t² F(it) - (6/π) t P(it) + (36/π²) (49 E₄³ - 25 E₆²)(it)`, where
`P = 98 E₂ E₄³ - 50 E₂ E₆² - 48 E₄² E₆ = 34560 E₄² X₆,₁ + 50 E₂ (1008 E₄ X₈,₁ + 720 E₆ X₆,₁)`,
and `D(t) = H₄⁵ (2 H₄² + 7 H₄ H₂ + 7 H₂²)(it)` [Lee, proof of Prop. 6.4]. -/
private lemma F₂₄_div_G₂₄_inv {t : ℝ} (ht : 0 < t) :
    F₂₄.resToImagAxis t⁻¹ / G₂₄.resToImagAxis t⁻¹ =
      ((t : ℂ) ^ 2 * F₂₄.resToImagAxis t - 6 / π * (34560 *
        (E₄ : ℍ → ℂ).resToImagAxis t ^ 2 * ((t : ℂ) * X₆₁.resToImagAxis t) +
        50 * E2.resToImagAxis t * (1008 * (E₄ : ℍ → ℂ).resToImagAxis t *
          ((t : ℂ) * X₈₁.resToImagAxis t) + 720 * (E₆ : ℍ → ℂ).resToImagAxis t *
          ((t : ℂ) * X₆₁.resToImagAxis t))) +
        36 / π ^ 2 * (49 * (E₄ : ℍ → ℂ).resToImagAxis t ^ 3 -
          25 * (E₆ : ℍ → ℂ).resToImagAxis t ^ 2)) /
      (H₄.resToImagAxis t ^ 5 * (2 * H₄.resToImagAxis t ^ 2 +
        7 * H₄.resToImagAxis t * H₂.resToImagAxis t + 7 * H₂.resToImagAxis t ^ 2)) := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  set z : ℍ := ⟨I * t, by simp [ht]⟩ with hz
  have hzc : (z : ℂ) = I * t := rfl
  have hSz : S • z = ⟨I * ((t⁻¹ : ℝ) : ℂ), by simp [ht]⟩ := by
    apply UpperHalfPlane.ext
    rw [coe_S_smul, hzc, UpperHalfPlane.coe_mk, div_eq_iff (mul_ne_zero I_ne_zero ht0),
      Complex.ofReal_inv, show I * (t : ℂ)⁻¹ * (I * t) = I ^ 2 * ((t : ℂ)⁻¹ * t) by ring,
      inv_mul_cancel₀ ht0, I_sq, mul_one]
  have hrinv : ∀ f : ℍ → ℂ, f.resToImagAxis t⁻¹ = f (S • z) := fun f => by
    rw [hSz]
    simp [Function.resToImagAxis, ht]
  have hr : ∀ f : ℍ → ℂ, f.resToImagAxis t = f z := fun f => by
    simp [Function.resToImagAxis, ht, hz]
  have hE2 : E2 (S • z) = -(t : ℂ) ^ 2 * E2 z + 6 * t / π := by
    rw [E₂_S_transform, hzc]
    have h1 : (π : ℂ) * I * (I * t) = -(π * t) := by linear_combination (π * t : ℂ) * I_sq
    rw [h1, mul_pow, I_sq]
    field_simp
    ring
  have hE4 : E₄ (S • z) = (t : ℂ) ^ 4 * E₄ z := by
    rw [E₄_S_transform, hzc, mul_pow, I_pow_four, one_mul]
  have hE6 : E₆ (S • z) = -((t : ℂ) ^ 6 * E₆ z) := by
    rw [E₆_S_transform, hzc, mul_pow, show I ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]
    ring
  have hFS : F₂₄ (S • z) = (t : ℂ) ^ 14 * ((t : ℂ) ^ 2 * F₂₄ z - 6 / π * (34560 *
      E₄ z ^ 2 * ((t : ℂ) * X₆₁ z) + 50 * E2 z * (1008 * E₄ z * ((t : ℂ) * X₈₁ z) +
        720 * E₆ z * ((t : ℂ) * X₆₁ z))) + 36 / π ^ 2 * (49 * E₄ z ^ 3 - 25 * E₆ z ^ 2)) := by
    unfold F₂₄ X₆₁ X₈₁
    rw [hE2, hE4, hE6]
    ring
  have hGS : G₂₄ (S • z) = (t : ℂ) ^ 14 * (H₄ z ^ 5 * (2 * H₄ z ^ 2 + 7 * H₄ z * H₂ z +
      7 * H₂ z ^ 2)) := by
    unfold G₂₄
    rw [H₂_S_smul, H₄_S_smul, hzc, mul_pow, I_sq]
    ring
  rw [hrinv, hrinv, hr, hr, hr, hr, hr, hr, hr, hr, hFS, hGS,
    mul_div_mul_left _ _ (pow_ne_zero 14 ht0)]

private lemma tendsto_F₂₄_div_G₂₄_inv :
    Tendsto (fun t : ℝ => F₂₄.resToImagAxis t⁻¹ / G₂₄.resToImagAxis t⁻¹) atTop
      (𝓝 (432 / π ^ 2 : ℂ)) := by
  have hF2 := tendsto_pow_mul_resToImagAxis_of_q (m := 3) (by norm_num) tendsto_F₂₄_div 2
  have hX6 := tendsto_pow_mul_resToImagAxis_of_q (m := 1) (by norm_num)
    (by simpa only [pow_one] using tendsto_X₆₁_div) 1
  have hX8 := tendsto_pow_mul_resToImagAxis_of_q (m := 1) (by norm_num)
    (by simpa only [pow_one] using tendsto_X₈₁_div) 1
  simp only [pow_one] at hX6 hX8
  have hE2 := Function.tendsto_resToImagAxis_atImInfty E2 1 tendsto_E2_atImInfty
  have hE4 := Function.tendsto_resToImagAxis_atImInfty (E₄
      : ℍ → ℂ) 1 (EisensteinSeries.tendsto_E_atImInfty (k := 4))
  have hE6 := Function.tendsto_resToImagAxis_atImInfty (E₆
      : ℍ → ℂ) 1 (EisensteinSeries.tendsto_E_atImInfty (k := 6))
  have hH2 := Function.tendsto_resToImagAxis_atImInfty H₂ 0 H₂_tendsto_atImInfty
  have hH4 := Function.tendsto_resToImagAxis_atImInfty H₄ 1 H₄_tendsto_atImInfty
  have hN := (hF2.sub ((tendsto_const_nhds (x := (6 / π : ℂ))).mul
    ((((hE4.pow 2).const_mul 34560).mul hX6).add
      ((hE2.const_mul 50).mul (((hE4.const_mul 1008).mul hX8).add
        ((hE6.const_mul 720).mul hX6)))))).add
    ((tendsto_const_nhds (x := (36 / π ^ 2 : ℂ))).mul
      (((hE4.pow 3).const_mul 49).sub ((hE6.pow 2).const_mul 25)))
  have hD := (hH4.pow 5).mul ((((hH4.pow 2).const_mul 2).add ((hH4.const_mul 7).mul hH2)).add
    ((hH2.pow 2).const_mul 7))
  have hQ := hN.div hD (by norm_num)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  convert hQ.congr' ?_ using 2
  · field_simp
    norm_num
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact (F₂₄_div_G₂₄_inv ht).symm

/-- [Lee, Prop. 6.4] $\operatorname{Re} F_{24}(it) / \operatorname{Re} G_{24}(it) \to 432/\pi^2$
as $t \to 0^+$. -/
public theorem F₂₄divG₂₄_rightLimitAt_zero :
    Tendsto F₂₄divG₂₄Real (𝓝[>] 0) (𝓝 (432 * π ^ (-2 : ℤ))) := by
  have hQc : Tendsto (fun t : ℝ => F₂₄.resToImagAxis t / G₂₄.resToImagAxis t) (𝓝[>] 0)
      (𝓝 (432 / π ^ 2 : ℂ)) :=
    (tendsto_F₂₄_div_G₂₄_inv.comp tendsto_inv_nhdsGT_zero).congr'
      (Eventually.of_forall fun t => by simp only [Function.comp_apply, inv_inv])
  have hRe := (Complex.continuous_re.tendsto _).comp hQc
  have hval : (432 / π ^ 2 : ℂ).re = 432 * π ^ (-2 : ℤ) := by
    rw [show (432 / π ^ 2 : ℂ) = ((432 / π ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re,
      zpow_neg, zpow_ofNat, div_eq_mul_inv]
  rw [hval] at hRe
  refine hRe.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hF := F₂₄_imag_axis_real t ht
  have hG := G₂₄_imag_axis_real t ht
  have hF' : F₂₄.resToImagAxis t = (F₂₄Real t : ℂ) :=
    Complex.ext (by simp [F₂₄Real]) (by simpa using hF)
  have hG' : G₂₄.resToImagAxis t = (G₂₄Real t : ℂ) :=
    Complex.ext (by simp [G₂₄Real]) (by simpa using hG)
  simp only [Function.comp_apply, hF', hG', ← Complex.ofReal_div, Complex.ofReal_re,
    F₂₄divG₂₄Real]

/-! ### The inequalities -/

/-- [Lee, (59)], [CKMRV, (4.1)] For $t > 0$,
$\operatorname{Re} F_{24}(it) + \frac{432}{\pi^2} \operatorname{Re} G_{24}(it) > 0$. -/
public theorem FG₂₄_inequality_1 {t : ℝ} (ht : 0 < t) :
    F₂₄Real t + 432 * π ^ (-2 : ℤ) * G₂₄Real t > 0 := by
  have hcoef : 0 < (432 : ℝ) * π ^ (-2 : ℤ) := mul_pos (by norm_num) (zpow_pos Real.pi_pos _)
  exact add_pos (F₂₄_pos.2 t ht) (mul_pos hcoef (G₂₄_pos.2 t ht))

private lemma F₂₄divG₂₄Real_le {t : ℝ} (ht : 0 < t) : F₂₄divG₂₄Real t ≤ 432 * π ^ (-2 : ℤ) := by
  refine ge_of_tendsto F₂₄divG₂₄_rightLimitAt_zero ?_
  have hul : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ≤ t :=
    mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds ht))
      (fun u hu => le_of_lt (by simpa [Set.mem_Iio] using hu.2))
  filter_upwards [self_mem_nhdsWithin, hul] with u hu0 hut
  exact F₂₄divG₂₄_strictAntiOn.antitoneOn hu0 ht hut

/-- [Lee, (60)], [CKMRV, (4.4)] For $t > 0$,
$\operatorname{Re} F_{24}(it) - \frac{432}{\pi^2} \operatorname{Re} G_{24}(it) < 0$. -/
public theorem FG₂₄_inequality_2 {t : ℝ} (ht : 0 < t) :
    F₂₄Real t - 432 * π ^ (-2 : ℤ) * G₂₄Real t < 0 := by
  have hGpos : 0 < G₂₄Real t := G₂₄_pos.2 t ht
  have hquot : F₂₄Real t / G₂₄Real t < 432 * π ^ (-2 : ℤ) :=
    lt_of_lt_of_le (F₂₄divG₂₄_strictAntiOn (half_pos ht) ht (half_lt_self ht))
      (F₂₄divG₂₄Real_le (half_pos ht))
  rw [div_lt_iff₀ hGpos] at hquot
  linarith

end

end MathlibExt.Geometry.SpherePacking.Dim24
