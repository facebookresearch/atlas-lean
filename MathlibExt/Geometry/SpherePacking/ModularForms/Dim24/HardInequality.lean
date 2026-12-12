/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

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

public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.FGInequalities
public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.HardInequalityAxis
public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.LocalAntiSerre
import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.NumberTheory.ModularForms.SlashGenerators.Helpers

/-!
# The "harder" inequality for the 24-dimensional magic function

Cohn, Kumar, Miller, Radchenko and Viazovska need, for `t ≥ 1` [CKMRV, (4.5), Lemma A.3], in
the form of [Lee, (61)],

`(725760/π) e^{2πt} (t - 10/(3π)) ≤ t¹⁰ (-F(i/t) + (432/π²) G(i/t)) / Δ(i/t)²`,

where `F = F₂₄` and `G = G₂₄` are the numerators of the kernels `φ = -F/Δ²` and `ψ_S = -G/Δ²`.
We follow Lee's algebraic proof [Lee, §6.3]. For `1 ≤ t ≤ 10/(3π)` the left side is `≤ 0` and
the right side is positive by [Lee, (60)]. For `t > 10/(3π)`, by `Δ(it) < e^{-2πt}` it suffices
to show, with `τ = 1/t`, that

`g(τ) = 432/π² - F(iτ)/G(iτ) - 725760 (Δ(iτ)/G(iτ)) u(τ) > 0` on `(0, 3π/10)` [Lee, (68)].

We have `g(0⁺) = 0` and `g' = 2π L̃ / G²` with
`L̃ = L₁,₀ - 725760 Δ ((∂₁₂ G) u - G v)`. The Serre derivative of weight `30` of `L̃` is
`725760 Δ G h` [Lee, (69), (70)], positive on `(0, 3π/10)` since `h > 0` there, and
`L̃(3π/10) > 0`; by the local anti-Serre lemma `L̃ > 0`, so `g` is increasing and positive
[Lee, Prop. 6.8].

## Main definitions

* `serreD12G₂₄`: `∂₁₂ G₂₄ = D G₂₄ - E₂ G₂₄`.
* `leeLTilde`: Lee's function `L̃₁,₀`.
* `leeG`: Lee's function `g`.

## Main statements

* `D_serreD12G₂₄`: `∂₁₈ ∂₁₂ G₂₄ = ((37 E₄ - E₂²)/24) G₂₄`.
* `leeLTilde_serre`: the Serre derivative of `L̃` is `725760 Δ G h` [Lee, (69), (70)].
* `leeLTilde_pos`: `L̃ > 0` on `(0, 3π/10]`.
* `hasDerivAt_leeG`, `tendsto_leeG_zero`, `leeG_pos`: [Lee, Prop. 6.8].
* `B₂₄_gt_main`: the inequality [Lee, (61)], [CKMRV, Lemma A.3].

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, (4.5) and Appendix A.
* [Lee] S. Lee, *Algebraic proof of modular form inequalities for optimal sphere packings*,
  arXiv:2406.14659, Section 6.3.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24
open ModularForm (E₄ E₆)
open Derivative
open EisensteinSeries

open MathlibExt.Discriminant MathlibExt.ImaginaryAxis MathlibExt.Quasimodular
  MathlibExt.SerreDerivative MathlibExt.SlashGenerators MathlibExt.ThetaConstants

open UpperHalfPlane hiding I
open Complex Filter Topology ModularGroup Set

open scoped Real ModularForm Manifold Derivative

noncomputable section

/-! ### `∂₁₂ G₂₄` -/

/-- The function on $\mathbb{H}$ given by $z \mapsto s(z) + E_2(z)\,G_{24}(z)/6$, where
$s = \tfrac73 H_2^5 (H_2^3 + 4 H_2^2 H_4 + 6 H_2 H_4^2 + 4 H_4^3)$ is `serreDG₂₄` and
$G_{24} = H_2^5 (2 H_2^2 + 7 H_2 H_4 + 7 H_4^2)$ is `G₂₄`. -/
@[expose] public def serreD12G₂₄ (z : ℍ) : ℂ := serreDG₂₄ z + E2 z * G₂₄ z / 6

/-- `∂₁₂ G₂₄ = D G₂₄ - E₂ G₂₄`. -/
private theorem serreD12G₂₄_eq (z : ℍ) : serreD12G₂₄ z = D G₂₄ z - E2 z * G₂₄ z := by
  rw [serreD12G₂₄, D_G₂₄]
  ring

private lemma serreDG₂₄_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) serreDG₂₄ := by
  rw [← serre_D_G₂₄]
  exact serreDerivative_mdifferentiable _ G₂₄_mdifferentiable

/-- `∂₁₂ G₂₄` is holomorphic. -/
private theorem serreD12G₂₄_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) serreD12G₂₄ := by
  have h : serreD12G₂₄ = serreDG₂₄ + (6⁻¹ : ℂ) • (E2 * G₂₄) := by
    funext z
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, serreD12G₂₄]
    ring
  rw [h]
  exact serreDG₂₄_mdifferentiable.add ((E2_mdifferentiable.mul G₂₄_mdifferentiable).const_smul _)

/-- `∂₁₂ G₂₄` is real on the imaginary axis. -/
private theorem serreD12G₂₄_imag_axis_real : ResToImagAxis.Real serreD12G₂₄ := by
  have h : serreD12G₂₄ = serreDG₂₄ + (6⁻¹ : ℝ) • (E2 * G₂₄) := by
    funext z
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Complex.real_smul, serreD12G₂₄]
    push_cast
    ring
  rw [h]
  exact serreDG₂₄_imag_axis_real.add (E₂_imag_axis_real.mul G₂₄_imag_axis_real).smul

/-- For $z \in \mathbb{H}$, with $g = s + E_2 G_{24}/6$ the function `serreD12G₂₄` (where $s$ is
`serreDG₂₄`),
$(Dg)(z) = \tfrac32 E_2(z)\,g(z) + \frac{37 E_4(z) - E_2(z)^2}{24}\,G_{24}(z)$, where
$D = \frac{1}{2\pi i}\frac{d}{dz}$; equivalently,
$(\partial_{18} g)(z) = \frac{37 E_4(z) - E_2(z)^2}{24}\,G_{24}(z)$ for the Serre derivative
$\partial_k F = DF - \tfrac{k}{12} E_2 F$. -/
public theorem D_serreD12G₂₄ (z : ℍ) :
    D serreD12G₂₄ z = 3 / 2 * E2 z * serreD12G₂₄ z + (37 * E₄ z - E2 z ^ 2) / 24 * G₂₄ z := by
  have hS : D serreDG₂₄ z = 14 / 9 * E₄ z * G₂₄ z + 16 * 12⁻¹ * E2 z * serreDG₂₄ z := by
    have h := MLDE_G₂₄_apply z
    rw [serre_D_G₂₄, serreDerivative_apply] at h
    linear_combination h
  have h := (hasDerivAt_ofComplex_of_D_eq serreDG₂₄_mdifferentiable hS).add
    (((hasDerivAt_E₂ z).mul
      (hasDerivAt_ofComplex_of_D_eq G₂₄_mdifferentiable (D_G₂₄ z))).div_const 6)
  simp only [ofComplex_apply] at h
  exact D_eq_of_hasDerivAt (F := serreD12G₂₄) (h.congr_deriv (by unfold serreD12G₂₄; ring))

/-! ### Derivatives along the imaginary axis -/

private lemma hasDerivAt_ΔReal {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt ΔReal (-2 * π * ((E2.resToImagAxis τ).re * ΔReal τ)) τ := by
  refine (hasDerivAt_re_resToImagAxis Δ Δ_mdifferentiable τ hτ).congr_deriv ?_
  rw [show (D Δ).resToImagAxis τ = D Δ (axisPt τ hτ) from resToImagAxis_eq_axisPt _ hτ,
    ModularForm.normalizedDerivOfComplex_discriminant, Pi.mul_apply,
    E₂_imag_axis_real.apply_axisPt hτ,
    show ModularForm.discriminant (axisPt τ hτ) = Δ (axisPt τ hτ) from rfl,
    Delta_imag_axis_real.apply_axisPt hτ,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

private lemma hasDerivAt_G₂₄Real {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt G₂₄Real (-2 * π * ((serreD12G₂₄.resToImagAxis τ).re +
      (E2.resToImagAxis τ).re * G₂₄Real τ)) τ := by
  refine (hasDerivAt_re_resToImagAxis G₂₄ G₂₄_mdifferentiable τ hτ).congr_deriv ?_
  have h : D G₂₄ (axisPt τ hτ) = serreD12G₂₄ (axisPt τ hτ) +
      E2 (axisPt τ hτ) * G₂₄ (axisPt τ hτ) := by
    rw [serreD12G₂₄_eq]
    ring
  rw [show (D G₂₄).resToImagAxis τ = D G₂₄ (axisPt τ hτ) from resToImagAxis_eq_axisPt _ hτ, h,
    serreD12G₂₄_imag_axis_real.apply_axisPt hτ, E₂_imag_axis_real.apply_axisPt hτ,
    G₂₄_imag_axis_real.apply_axisPt hτ, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.ofReal_re]
  rfl

private lemma hasDerivAt_serreD12G₂₄Real {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun t => (serreD12G₂₄.resToImagAxis t).re)
      (-2 * π * (3 / 2 * (E2.resToImagAxis τ).re * (serreD12G₂₄.resToImagAxis τ).re +
        (37 * ((E₄ : ℍ → ℂ).resToImagAxis τ).re - (E2.resToImagAxis τ).re ^ 2) / 24 *
          G₂₄Real τ)) τ := by
  refine (hasDerivAt_re_resToImagAxis serreD12G₂₄ serreD12G₂₄_mdifferentiable τ hτ).congr_deriv ?_
  rw [show (D serreD12G₂₄).resToImagAxis τ = D serreD12G₂₄ (axisPt τ hτ) from
      resToImagAxis_eq_axisPt _ hτ,
    D_serreD12G₂₄, serreD12G₂₄_imag_axis_real.apply_axisPt hτ, E₂_imag_axis_real.apply_axisPt hτ,
    E₄_imag_axis_real.apply_axisPt hτ, G₂₄_imag_axis_real.apply_axisPt hτ]
  rw [show (3 / 2 : ℂ) * ((E2.resToImagAxis τ).re : ℂ) * ((serreD12G₂₄.resToImagAxis τ).re : ℂ) +
      (37 * (((E₄ : ℍ → ℂ).resToImagAxis τ).re : ℂ) - ((E2.resToImagAxis τ).re : ℂ) ^ 2) / 24 *
        ((G₂₄.resToImagAxis τ).re : ℂ) =
      ((3 / 2 * (E2.resToImagAxis τ).re * (serreD12G₂₄.resToImagAxis τ).re +
        (37 * ((E₄ : ℍ → ℂ).resToImagAxis τ).re - (E2.resToImagAxis τ).re ^ 2) / 24 *
          (G₂₄.resToImagAxis τ).re : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  rfl

/-- The derivative of `t ↦ L₁,₀(it)`, from `∂₃₀ L₁,₀ = 5486745600 Δ X₈,₂ G₂₄` [Lee, (66)], with
`X₈,₂ = (5 E₄² + 2 E₂ E₆ - 7 E₂² E₄)/362880` written out. -/
private lemma hasDerivAt_L₁₀₂₄Real {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun t => (L₁₀₂₄.resToImagAxis t).re)
      (-2 * π * (5486745600 * ΔReal τ * ((5 * ((E₄ : ℍ → ℂ).resToImagAxis τ).re ^ 2 +
        2 * (E2.resToImagAxis τ).re * ((E₆ : ℍ → ℂ).resToImagAxis τ).re -
        7 * (E2.resToImagAxis τ).re ^ 2 * ((E₄ : ℍ → ℂ).resToImagAxis τ).re) / 362880) *
          G₂₄Real τ + 30 / 12 * (E2.resToImagAxis τ).re * (L₁₀₂₄.resToImagAxis τ).re)) τ := by
  refine (hasDerivAt_re_resToImagAxis L₁₀₂₄ L₁₀₂₄_mdifferentiable τ hτ).congr_deriv ?_
  have h : D L₁₀₂₄ (axisPt τ hτ) = 5486745600 * Δ (axisPt τ hτ) * X₈₂ (axisPt τ hτ) *
      G₂₄ (axisPt τ hτ) + 30 / 12 * E2 (axisPt τ hτ) * L₁₀₂₄ (axisPt τ hτ) := by
    have h := congrFun serre_D_L₁₀₂₄ (axisPt τ hτ)
    rw [serreDerivative_apply] at h
    simp only [Pi.mul_apply, Pi.ofNat_apply] at h
    linear_combination h
  rw [show (D L₁₀₂₄).resToImagAxis τ = D L₁₀₂₄ (axisPt τ hτ) from resToImagAxis_eq_axisPt _ hτ, h,
    Delta_imag_axis_real.apply_axisPt hτ, X₈₂_imag_axis_real.apply_axisPt hτ,
    G₂₄_imag_axis_real.apply_axisPt hτ, E₂_imag_axis_real.apply_axisPt hτ,
    L₁₀₂₄_imag_axis_real.apply_axisPt hτ, X₈₂_re_eq hτ]
  rw [show (5486745600 : ℂ) * ((Δ.resToImagAxis τ).re : ℂ) *
      (((5 * ((E₄ : ℍ → ℂ).resToImagAxis τ).re ^ 2 +
        2 * (E2.resToImagAxis τ).re * ((E₆ : ℍ → ℂ).resToImagAxis τ).re -
        7 * (E2.resToImagAxis τ).re ^ 2 * ((E₄ : ℍ → ℂ).resToImagAxis τ).re) / 362880 : ℝ) : ℂ) *
        ((G₂₄.resToImagAxis τ).re : ℂ) +
      30 / 12 * ((E2.resToImagAxis τ).re : ℂ) * ((L₁₀₂₄.resToImagAxis τ).re : ℂ) =
      ((5486745600 * (Δ.resToImagAxis τ).re *
      ((5 * ((E₄ : ℍ → ℂ).resToImagAxis τ).re ^ 2 +
        2 * (E2.resToImagAxis τ).re * ((E₆ : ℍ → ℂ).resToImagAxis τ).re -
        7 * (E2.resToImagAxis τ).re ^ 2 * ((E₄ : ℍ → ℂ).resToImagAxis τ).re) / 362880) *
        (G₂₄.resToImagAxis τ).re +
      30 / 12 * (E2.resToImagAxis τ).re * (L₁₀₂₄.resToImagAxis τ).re : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re]
  rfl

/-- `L₁,₀(it) = (D F₂₄)(it) G₂₄(it) - F₂₄(it) (∂₁₂ G₂₄ + E₂ G₂₄)(it)`. -/
private lemma L₁₀₂₄_re_eq {τ : ℝ} (hτ : 0 < τ) :
    (L₁₀₂₄.resToImagAxis τ).re = ((D F₂₄).resToImagAxis τ).re * G₂₄Real τ -
      F₂₄Real τ * ((serreD12G₂₄.resToImagAxis τ).re + (E2.resToImagAxis τ).re * G₂₄Real τ) := by
  have h : L₁₀₂₄ (axisPt τ hτ) = D F₂₄ (axisPt τ hτ) * G₂₄ (axisPt τ hτ) -
      F₂₄ (axisPt τ hτ) * (serreD12G₂₄ (axisPt τ hτ) +
        E2 (axisPt τ hτ) * G₂₄ (axisPt τ hτ)) := by
    rw [serreD12G₂₄_eq]
    change D F₂₄ _ * G₂₄ _ - F₂₄ _ * D G₂₄ _ = _
    ring
  rw [resToImagAxis_eq_axisPt L₁₀₂₄ hτ, h,
    show (D F₂₄).resToImagAxis τ = D F₂₄ (axisPt τ hτ) from resToImagAxis_eq_axisPt _ hτ,
    G₂₄_imag_axis_real.apply_axisPt hτ, F₂₄_imag_axis_real.apply_axisPt hτ,
    serreD12G₂₄_imag_axis_real.apply_axisPt hτ, E₂_imag_axis_real.apply_axisPt hτ,
    ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.sub_re,
    Complex.re_mul_ofReal, Complex.ofReal_re]
  rfl

/-! ### The function `L̃` -/

/-- Lee's function $\tilde L_{1,0}$ [Lee, proof of Prop. 6.8]: for real $\tau$,

$$\tilde L_{1,0}(\tau) = \operatorname{Re} L_{1,0}(i\tau) -
725760\,\operatorname{Re}\Delta(i\tau)\,\big(\operatorname{Re} g(i\tau)\,u(\tau) -
\operatorname{Re} G_{24}(i\tau)\,v(\tau)\big),$$

where $L_{1,0} = (DF_{24})\,G_{24} - F_{24}\,(DG_{24})$, $g = s + E_2 G_{24}/6$ is
`serreD12G₂₄` (with $s$ the function `serreDG₂₄`), $u$ and $v$ are `leeU` and `leeV`, and
every value at $i\tau$ is $0$ when $\tau \le 0$. -/
@[expose] public def leeLTilde (τ : ℝ) : ℝ :=
  (L₁₀₂₄.resToImagAxis τ).re -
    725760 * ΔReal τ * ((serreD12G₂₄.resToImagAxis τ).re * leeU τ - G₂₄Real τ * leeV τ)

/-- [Lee, (69), (70)] For $\tau > 0$, Lee's function $\tilde L = \tilde L_{1,0}$ (`leeLTilde`) is
differentiable at $\tau$, and

$$-\frac{1}{2\pi}\,\tilde L'(\tau) - \frac{30}{12}\,\operatorname{Re} E_2(i\tau)\,\tilde L(\tau) =
725760\,\operatorname{Re}\Delta(i\tau)\,\operatorname{Re} G_{24}(i\tau)\,h(\tau),$$

where $h$ is `leeH`. -/
public theorem leeLTilde_serre {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt leeLTilde (deriv leeLTilde τ) τ ∧
      -(2 * π)⁻¹ * deriv leeLTilde τ - 30 / 12 * (E2.resToImagAxis τ).re * leeLTilde τ =
        725760 * ΔReal τ * G₂₄Real τ * leeH τ := by
  have h := (hasDerivAt_L₁₀₂₄Real hτ).sub (((hasDerivAt_ΔReal hτ).const_mul 725760).mul
    (((hasDerivAt_serreD12G₂₄Real hτ).mul (hasDerivAt_leeU hτ)).sub
      ((hasDerivAt_G₂₄Real hτ).mul (hasDerivAt_leeV hτ))))
  have hd : HasDerivAt leeLTilde _ τ := h
  refine ⟨hd.differentiableAt.hasDerivAt, ?_⟩
  rw [hd.deriv]
  simp only [Pi.mul_apply, Pi.sub_apply]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  unfold leeLTilde leeH leeHPoly
  field_simp
  ring

/-- `L̃(3π/10) > 0`: there `u = 0` and `v > 0`, so `L̃ = L₁,₀ + 725760 Δ G₂₄ v`. -/
private lemma leeLTilde_endpoint_pos : 0 < leeLTilde (3 * π / 10) := by
  have hτ : 0 < 3 * π / 10 := by positivity
  unfold leeLTilde
  rw [leeU_endpoint]
  have hL := L₁₀₂₄_pos.2 _ hτ
  have hΔ : 0 < ΔReal (3 * π / 10) := Delta_imag_axis_pos.2 _ hτ
  have hG : 0 < G₂₄Real (3 * π / 10) := G₂₄_pos.2 _ hτ
  have hv := leeV_endpoint_pos
  have : 0 < ΔReal (3 * π / 10) * (G₂₄Real (3 * π / 10) * leeV (3 * π / 10)) :=
    mul_pos hΔ (mul_pos hG hv)
  nlinarith

/-- [Lee, proof of Prop. 6.8] For $0 < \tau \le 3\pi/10$, Lee's function
$\tilde L_{1,0}$ (`leeLTilde`) satisfies $\tilde L_{1,0}(\tau) > 0$. -/
public theorem leeLTilde_pos {τ : ℝ} (hτ : 0 < τ) (hτ0 : τ ≤ 3 * π / 10) :
    0 < leeLTilde τ := by
  refine pos_of_serre_pos_Ioc (f' := deriv leeLTilde) (d := ΔReal)
    (e := fun x => (E2.resToImagAxis x).re) (k := 30)
    (fun x hx => Delta_imag_axis_pos.2 x hx.1) (fun x hx => hasDerivAt_ΔReal hx.1)
    (fun x hx => (leeLTilde_serre hx.1).1) (fun x hx => ?_) leeLTilde_endpoint_pos τ ⟨hτ, hτ0⟩
  rw [(leeLTilde_serre hx.1).2]
  exact mul_pos (mul_pos (mul_pos (by norm_num) (Delta_imag_axis_pos.2 x hx.1))
    (G₂₄_pos.2 x hx.1)) (leeH_pos hx.1 hx.2.le)

/-! ### The function `g` -/

/-- Lee's function $g$ [Lee, (68), Prop. 6.8]: for real $\tau$,

$$g(\tau) = \frac{432}{\pi^2} -
\frac{\operatorname{Re} F_{24}(i\tau)}{\operatorname{Re} G_{24}(i\tau)} -
725760\,\frac{\operatorname{Re}\Delta(i\tau)}{\operatorname{Re} G_{24}(i\tau)}\,u(\tau),$$

where $u$ is `leeU`, every value at $i\tau$ is $0$ when $\tau \le 0$, and $x/0 = 0$. -/
@[expose] public def leeG (τ : ℝ) : ℝ :=
  432 * π ^ (-2 : ℤ) - F₂₄divG₂₄Real τ - 725760 * (ΔReal τ / G₂₄Real τ) * leeU τ

/-- [Lee, proof of Prop. 6.8] For $\tau > 0$, Lee's function $g$ (`leeG`) has derivative
$2\pi\,\tilde L_{1,0}(\tau) / \big(\operatorname{Re} G_{24}(i\tau)\big)^2$ at $\tau$, where
$\tilde L_{1,0}$ is `leeLTilde`. -/
public theorem hasDerivAt_leeG {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt leeG (2 * π * leeLTilde τ / G₂₄Real τ ^ 2) τ := by
  have hG : G₂₄Real τ ≠ 0 := (G₂₄_pos.2 τ hτ).ne'
  have hF : HasDerivAt F₂₄Real (-2 * π * ((D F₂₄).resToImagAxis τ).re) τ :=
    hasDerivAt_re_resToImagAxis F₂₄ F₂₄_mdifferentiable τ hτ
  have hq := ((hasDerivAt_ΔReal hτ).div (hasDerivAt_G₂₄Real hτ) hG).const_mul 725760
  have h := ((hasDerivAt_const τ (432 * π ^ (-2 : ℤ))).sub
    (hF.div (hasDerivAt_G₂₄Real hτ) hG)).sub (hq.mul (hasDerivAt_leeU hτ))
  refine h.congr_deriv ?_
  simp only [Pi.div_apply]
  have hL := L₁₀₂₄_re_eq hτ
  unfold leeLTilde
  rw [hL]
  field_simp
  ring

/-! ### The limit of `g` at `0` -/

/-- `G₂₄` at `i/t` divided by `t¹⁴`: `H₄⁵ (2 H₄² + 7 H₄ H₂ + 7 H₂²)` at `it`. -/
private def gTilde (t : ℝ) : ℝ :=
  (H₄.resToImagAxis t).re ^ 5 * (2 * (H₄.resToImagAxis t).re ^ 2 +
    7 * (H₄.resToImagAxis t).re * (H₂.resToImagAxis t).re + 7 * (H₂.resToImagAxis t).re ^ 2)

private lemma G₂₄Real_inv {t : ℝ} (ht : 0 < t) : G₂₄Real t⁻¹ = t ^ 14 * gTilde t := by
  have h : G₂₄ (S • axisPt t ht) = (t : ℂ) ^ 14 * (H₄ (axisPt t ht) ^ 5 *
      (2 * H₄ (axisPt t ht) ^ 2 + 7 * H₄ (axisPt t ht) * H₂ (axisPt t ht) +
        7 * H₂ (axisPt t ht) ^ 2)) := by
    unfold G₂₄
    rw [H₂_S_smul, H₄_S_smul, coe_axisPt, mul_pow, I_sq]
    ring
  rw [S_smul_axisPt ht, H₂_imag_axis_real.apply_axisPt ht, H₄_imag_axis_real.apply_axisPt ht] at h
  unfold G₂₄Real gTilde
  rw [resToImagAxis_eq_axisPt _ (inv_pos.2 ht), h]
  rw [show (t : ℂ) ^ 14 * (((H₄.resToImagAxis t).re : ℂ) ^ 5 *
      (2 * ((H₄.resToImagAxis t).re : ℂ) ^ 2 +
        7 * ((H₄.resToImagAxis t).re : ℂ) * ((H₂.resToImagAxis t).re : ℂ) +
        7 * ((H₂.resToImagAxis t).re : ℂ) ^ 2)) =
      ((t ^ 14 * ((H₄.resToImagAxis t).re ^ 5 * (2 * (H₄.resToImagAxis t).re ^ 2 +
        7 * (H₄.resToImagAxis t).re * (H₂.resToImagAxis t).re +
        7 * (H₂.resToImagAxis t).re ^ 2)) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]

private lemma tendsto_gTilde : Tendsto gTilde atTop (𝓝 2) := by
  have hre : ∀ {F : ℍ → ℂ} {l : ℂ}, Tendsto F atImInfty (𝓝 l) →
      Tendsto (fun t => (F.resToImagAxis t).re) atTop (𝓝 l.re) := fun hF =>
    (Complex.continuous_re.tendsto _).comp (Function.tendsto_resToImagAxis_atImInfty _ _ hF)
  have h2 := hre H₂_tendsto_atImInfty
  have h4 := hre H₄_tendsto_atImInfty
  simp only [Complex.zero_re, Complex.one_re] at h2 h4
  have h := (h4.pow 5).mul ((((h4.pow 2).const_mul 2).add ((h4.const_mul 7).mul h2)).add
    ((h2.pow 2).const_mul 7))
  have h2' : (1 : ℝ) ^ 5 * (2 * 1 ^ 2 + 7 * 1 * 0 + 7 * 0 ^ 2) = 2 := by norm_num
  rw [h2'] at h
  exact h

private lemma tendsto_mul_exp : Tendsto (fun s : ℝ => s * Real.exp (-2 * π * s)) atTop (𝓝 0) := by
  have hπ : 0 < 2 * π := by positivity
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop hπ)).const_mul (2 * π)⁻¹
  rw [mul_zero] at h
  refine h.congr fun s => ?_
  simp only [Function.comp_apply, id_eq, pow_one]
  rw [show -(2 * π * s) = -2 * π * s by ring, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ hπ.ne', one_mul]

/-- `Δ(iτ)/G₂₄(iτ) · u(τ) → 0` as `τ → 0⁺`. -/
private lemma tendsto_Δ_div_G_mul_u :
    Tendsto (fun τ => ΔReal τ / G₂₄Real τ * leeU τ) (𝓝[>] 0) (𝓝 0) := by
  have hπ := Real.pi_pos
  have hsΔ : Tendsto (fun s => s * ΔReal s) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_mul_exp ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with s hs
      exact (mul_pos hs (Delta_imag_axis_pos.2 s hs)).le
    · filter_upwards [eventually_gt_atTop 0] with s hs
      exact mul_le_mul_of_nonneg_left (Delta_imag_axis_lt_exp hs).le hs.le
  have hΔ : Tendsto ΔReal atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsΔ ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with s hs
      exact (Delta_imag_axis_pos.2 s hs).le
    · filter_upwards [eventually_ge_atTop 1] with s hs
      have : 0 ≤ ΔReal s := (Delta_imag_axis_pos.2 s (lt_of_lt_of_le one_pos hs)).le
      nlinarith
  have hφ : Tendsto (fun s => (s * ΔReal s - 10 / (3 * π) * ΔReal s) / (π * gTilde s)) atTop
      (𝓝 0) := by
    have h := (hsΔ.sub (hΔ.const_mul (10 / (3 * π)))).div (tendsto_gTilde.const_mul π)
      (by positivity)
    have h0 : ((0 : ℝ) - 10 / (3 * π) * 0) / (π * 2) = 0 := by simp
    rw [h0] at h
    exact h
  refine (hφ.comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hτ0 : 0 < τ := hτ
  have hs : 0 < τ⁻¹ := inv_pos.2 hτ0
  have hGt : 0 < gTilde τ⁻¹ := by
    have h1 : 0 < G₂₄Real τ := G₂₄_pos.2 τ hτ0
    rw [show τ = (τ⁻¹)⁻¹ from (inv_inv τ).symm, G₂₄Real_inv hs] at h1
    exact pos_of_mul_pos_right h1 (by positivity)
  have hGt' := hGt.ne'
  have hΔe := ΔReal_inv hs
  have hGe := G₂₄Real_inv hs
  have hue := leeU_inv hs
  rw [inv_inv] at hΔe hGe hue
  simp only [Function.comp_apply]
  rw [hΔe, hGe, hue]
  field_simp

/-- [Lee, Prop. 6.8] Lee's function $g$ (`leeG`) satisfies $g(\tau) \to 0$ as $\tau \to 0^+$. -/
public theorem tendsto_leeG_zero : Tendsto leeG (𝓝[>] 0) (𝓝 0) := by
  have h := ((tendsto_const_nhds (x := 432 * π ^ (-2 : ℤ))).sub
    F₂₄divG₂₄_rightLimitAt_zero).sub (tendsto_Δ_div_G_mul_u.const_mul 725760)
  rw [sub_self, mul_zero, sub_zero] at h
  refine h.congr fun τ => ?_
  unfold leeG
  ring

/-- [Lee, Prop. 6.8] For $0 < \tau \le 3\pi/10$, Lee's function $g$ (`leeG`) satisfies
$g(\tau) > 0$. -/
public theorem leeG_pos {τ : ℝ} (hτ : 0 < τ) (hτ0 : τ ≤ 3 * π / 10) : 0 < leeG τ := by
  have hmono : StrictMonoOn leeG (Ioc 0 (3 * π / 10)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 _)
      (fun x hx => (hasDerivAt_leeG hx.1).continuousAt.continuousWithinAt) (fun x hx => ?_)
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_leeG hx.1).deriv]
    have hG : 0 < G₂₄Real x := G₂₄_pos.2 x hx.1
    exact div_pos (mul_pos (by positivity) (leeLTilde_pos hx.1 hx.2.le)) (pow_pos hG 2)
  have hhalf : 0 ≤ leeG (τ / 2) := by
    refine le_of_tendsto tendsto_leeG_zero ?_
    have hul : ∀ᶠ σ in 𝓝[>] (0 : ℝ), σ ≤ τ / 2 :=
      mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds (half_pos hτ)))
        (fun σ hσ => le_of_lt (by simpa [Set.mem_Iio] using hσ.2))
    filter_upwards [self_mem_nhdsWithin, hul] with σ hσ0 hσ
    exact hmono.monotoneOn ⟨hσ0, by linarith⟩ ⟨half_pos hτ, by linarith⟩ hσ
  exact hhalf.trans_lt (hmono ⟨half_pos hτ, by linarith⟩ ⟨hτ, hτ0⟩ (half_lt_self hτ))

/-! ### The inequality -/

/-- [Lee, (61)], [CKMRV, (4.5), Lemma A.3] For $t \ge 1$,

$$\frac{725760}{\pi}\,e^{2\pi t}\left(t - \frac{10}{3\pi}\right) <
\frac{t^{10}\left(-\operatorname{Re} F_{24}(i/t) +
\frac{432}{\pi^2}\operatorname{Re} G_{24}(i/t)\right)}{\big(\operatorname{Re}\Delta(i/t)\big)^2}.$$
-/
public theorem B₂₄_gt_main {t : ℝ} (ht : 1 ≤ t) :
    725760 / π * Real.exp (2 * π * t) * (t - 10 / (3 * π)) <
      t ^ 10 * (-(F₂₄Real (1 / t)) + 432 * π ^ (-2 : ℤ) * G₂₄Real (1 / t)) /
        ΔReal (1 / t) ^ 2 := by
  have hπ := Real.pi_pos
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hs : 0 < t⁻¹ := inv_pos.2 ht0
  rw [one_div]
  have hD1 : 0 < ΔReal t⁻¹ := Delta_imag_axis_pos.2 _ hs
  have hG1 : 0 < G₂₄Real t⁻¹ := G₂₄_pos.2 _ hs
  have hN : 0 < -(F₂₄Real t⁻¹) + 432 * π ^ (-2 : ℤ) * G₂₄Real t⁻¹ := by
    have := FG₂₄_inequality_2 hs
    linarith
  have hRHS : 0 < t ^ 10 * (-(F₂₄Real t⁻¹) + 432 * π ^ (-2 : ℤ) * G₂₄Real t⁻¹) /
      ΔReal t⁻¹ ^ 2 := div_pos (mul_pos (by positivity) hN) (by positivity)
  by_cases hcase' : t ≤ 10 / (3 * π)
  · refine lt_of_le_of_lt ?_ hRHS
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  · have hcase : 10 / (3 * π) < t := not_le.mp hcase'
    have hτ0 : t⁻¹ ≤ 3 * π / 10 := by
      rw [show 3 * π / 10 = (10 / (3 * π))⁻¹ by rw [inv_div]]
      exact inv_anti₀ (by positivity) hcase.le
    have hg := leeG_pos hs hτ0
    unfold leeG F₂₄divG₂₄Real at hg
    have hmain : 725760 * ΔReal t⁻¹ * leeU t⁻¹ <
        -(F₂₄Real t⁻¹) + 432 * π ^ (-2 : ℤ) * G₂₄Real t⁻¹ := by
      have hG1' : G₂₄Real t⁻¹ ≠ 0 := hG1.ne'
      have e : ∀ c : ℝ, (c - F₂₄Real t⁻¹ / G₂₄Real t⁻¹ -
          725760 * (ΔReal t⁻¹ / G₂₄Real t⁻¹) * leeU t⁻¹) * G₂₄Real t⁻¹ =
          -(F₂₄Real t⁻¹) + c * G₂₄Real t⁻¹ - 725760 * ΔReal t⁻¹ * leeU t⁻¹ := fun c => by
        generalize G₂₄Real t⁻¹ = G at hG1' ⊢
        field_simp
        ring
      have := mul_pos hg hG1
      rw [e] at this
      linarith
    have hu := leeU_inv ht0
    have hΔ := ΔReal_inv ht0
    have hΔt : 0 < ΔReal t := Delta_imag_axis_pos.2 _ ht0
    have hlt := Delta_imag_axis_lt_exp ht0
    have hc : 0 < 725760 / π * (t - 10 / (3 * π)) := mul_pos (by positivity) (by linarith)
    have hexp : Real.exp (2 * π * t) * ΔReal t ≤ 1 := by
      have h1 := mul_lt_mul_of_pos_left hlt (Real.exp_pos (2 * π * t))
      rw [← Real.exp_add, show 2 * π * t + -2 * π * t = 0 by ring, Real.exp_zero] at h1
      exact h1.le
    calc 725760 / π * Real.exp (2 * π * t) * (t - 10 / (3 * π))
        ≤ 725760 / π * (t - 10 / (3 * π)) / ΔReal t := by
          rw [le_div_iff₀ hΔt]
          nlinarith [mul_le_mul_of_nonneg_left hexp hc.le]
      _ = t ^ 10 * (725760 * ΔReal t⁻¹ * leeU t⁻¹) / ΔReal t⁻¹ ^ 2 := by
          rw [hu, hΔ]
          field_simp
      _ < t ^ 10 * (-(F₂₄Real t⁻¹) + 432 * π ^ (-2 : ℤ) * G₂₄Real t⁻¹) / ΔReal t⁻¹ ^ 2 := by
          exact div_lt_div_of_pos_right
            (mul_lt_mul_of_pos_left hmain (by positivity)) (by positivity)

end

end MathlibExt.Geometry.SpherePacking.Dim24
