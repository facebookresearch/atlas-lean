/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`SpherePacking/ModularForms/PhiTransform.lean`
(Sphere-Packing-Lean, https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean, at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef):
Copyright (c) 2024 The Sphere Packing Contributors. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Sphere Packing Contributors

`SpherePacking/ModularForms/EisensteinBase.lean`
(Sphere-Packing-Lean, https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean, at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef):
Copyright (c) the Sphere-Packing-Lean contributors; the source file carries no copyright line
or author list of its own.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Changes made: ported to Lean 4.36 and Mathlib v4.36.0, moved into the `MathlibExt` namespace,
and adapted the statements and proofs to this file and to the current Mathlib API.
-/

module

public import MathlibExt.NumberTheory.ModularForms.ImaginaryAxis.Restriction
public import MathlibExt.NumberTheory.ModularForms.Quasimodular.Eisenstein
public import MathlibExt.NumberTheory.ModularForms.ThetaConstants.SlashActions
public import MathlibExt.NumberTheory.ModularForms.Discriminant.Basic
public import MathlibExt.NumberTheory.ModularForms.Quasimodular.E2
import MathlibExt.NumberTheory.ModularForms.SerreDerivative.Basic
import MathlibExt.NumberTheory.ModularForms.SlashGenerators.Helpers
import MathlibExt.Tactic.FunPropExt

/-!
# The kernel `φ` of the 24-dimensional magic function

Cohn, Kumar, Miller, Radchenko and Viazovska build the `+1` Fourier eigenfunction of their
24-dimensional magic function from the weakly holomorphic quasimodular form
`φ = N / Δ²` of weight `-8` and depth `2` for `SL₂(ℤ)` [CKMRV, (2.1)], where

`N = (25 E₄⁴ - 49 E₆² E₄) + 48 E₆ E₄² E₂ + (-49 E₄³ + 25 E₆²) E₂²`.

Lee writes `F = -Δ² φ` [Lee, (5)]; this holomorphic quasimodular form of weight `16` and depth
`2` is `F₂₄` here. The transformation `z⁻² E₂(-1/z) = E₂(z) - 6i/(πz)` gives the quasimodularity
relation `z⁸ φ(-1/z) = φ(z) + φ₁(z)/z + φ₂(z)/z²` [CKMRV, (2.2)].

## Main definitions

* `F₂₄`: the numerator `-N`, as a polynomial in `E₂`, `E₄`, `E₆`.
* `φ₂₄`: the kernel `φ` of [CKMRV, (2.1)].
* `φ₂₄₁`, `φ₂₄₂`: the functions `φ₁`, `φ₂` of [CKMRV, (2.2)].
* `φ₂₄''`, `φ₂₄₁''`, `φ₂₄₂''`: their extensions to `ℂ` by `0` off the upper half-plane.

## Main statements

* `φ₂₄_S_transform`: the quasimodularity relation [CKMRV, (2.2)].
* `F₂₄_S_transform`: the same relation for `F₂₄`.
* `φ₂₄''_I_div`: its form on the imaginary axis,
  `t¹⁰ φ(i/t) = t² φ(it) - i t φ₁(it) - φ₂(it)` [CKMRV, (2.8)].
* `φ₂₄_imag_axis_real`, `φ₂₄₂_imag_axis_real`, `I_mul_φ₂₄₁_imag_axis_real`: `φ`, `φ₂` and
  `i φ₁` are real on the imaginary axis.
* `F₂₄_mdifferentiable`, `φ₂₄_mdifferentiable`: `F₂₄` and `φ` are holomorphic on `ℍ`.

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Section 2.
* [Lee] S. Lee, *Algebraic proof of modular form inequalities for optimal sphere packings*,
  arXiv:2406.14659, Section 6.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24
open scoped MathlibExt.FunPropExt
open ModularForm (E₄ E₆)
open EisensteinSeries

open MathlibExt.Discriminant MathlibExt.ImaginaryAxis MathlibExt.Quasimodular
  MathlibExt.SlashGenerators

open UpperHalfPlane hiding I
open Complex

open scoped Real ModularForm MatrixGroups Manifold

noncomputable section

/-- The holomorphic quasimodular form of weight $16$ and depth $2$ on $\mathbb{H}$

$$F_{24} = 49 E_2^2 E_4^3 - 25 E_2^2 E_6^2 - 48 E_2 E_4^2 E_6 - 25 E_4^4 + 49 E_4 E_6^2,$$

where $E_2$, $E_4$, $E_6$ are the normalized Eisenstein series. It is $F = -\Delta^2 \varphi$ in
[Lee, (5)] (the negative of the numerator of $\varphi$ in [CKMRV, (2.1)]). -/
@[expose] public def F₂₄ (z : ℍ) : ℂ :=
  49 * E2 z ^ 2 * E₄ z ^ 3 - 25 * E2 z ^ 2 * E₆ z ^ 2 - 48 * E2 z * E₄ z ^ 2 * E₆ z -
    25 * E₄ z ^ 4 + 49 * E₄ z * E₆ z ^ 2

/-- The weakly holomorphic quasimodular form of weight $-8$ and depth $2$ on $\mathbb{H}$
[CKMRV, (2.1)]: $\varphi = N / \Delta^2$, where

$$N = (25 E_4^4 - 49 E_6^2 E_4) + 48 E_6 E_4^2 E_2 + (-49 E_4^3 + 25 E_6^2) E_2^2,$$

$E_2$, $E_4$, $E_6$ are the normalized Eisenstein series and $\Delta$ is the modular
discriminant. -/
@[expose] public def φ₂₄ (z : ℍ) : ℂ :=
  ((25 * E₄ z ^ 4 - 49 * E₆ z ^ 2 * E₄ z) + 48 * E₆ z * E₄ z ^ 2 * E2 z +
      (-49 * E₄ z ^ 3 + 25 * E₆ z ^ 2) * E2 z ^ 2) / Δ z ^ 2

/-- The function $\varphi_1 = -\frac{6i}{\pi} \cdot \frac{48 E_6 E_4^2}{\Delta^2} - \frac{12 i}{\pi}
\cdot \frac{E_2 P}{\Delta^2}$ on $\mathbb{H}$, where $P = -49 E_4^3 + 25 E_6^2$, of the
quasimodularity relation [CKMRV, (2.2)]. -/
@[expose] public def φ₂₄₁ (z : ℍ) : ℂ :=
  -(6 * I / π) * (48 * E₆ z * E₄ z ^ 2) / Δ z ^ 2 -
    (12 * I / π) * (E2 z * (-49 * E₄ z ^ 3 + 25 * E₆ z ^ 2)) / Δ z ^ 2

/-- The function $\varphi_2 = -\dfrac{36\,(-49 E_4^3 + 25 E_6^2)}{\pi^2 \Delta^2}$ on
$\mathbb{H}$ of the quasimodularity relation [CKMRV, (2.2)]. -/
@[expose] public def φ₂₄₂ (z : ℍ) : ℂ :=
  -(36 * (-49 * E₄ z ^ 3 + 25 * E₆ z ^ 2)) / (π ^ 2 * Δ z ^ 2)

/-- The extension of `φ₂₄` to a function $\mathbb{C} \to \mathbb{C}$: it is $\varphi(z)$ for
$\operatorname{Im} z > 0$ and $0$ for $\operatorname{Im} z \le 0$. -/
@[expose] public def φ₂₄'' (z : ℂ) : ℂ := if hz : 0 < z.im then φ₂₄ ⟨z, hz⟩ else 0

/-- The extension of `φ₂₄₁` to a function $\mathbb{C} \to \mathbb{C}$: it is $\varphi_1(z)$ for
$\operatorname{Im} z > 0$ and $0$ for $\operatorname{Im} z \le 0$. -/
@[expose] public def φ₂₄₁'' (z : ℂ) : ℂ := if hz : 0 < z.im then φ₂₄₁ ⟨z, hz⟩ else 0

/-- The extension of `φ₂₄₂` to a function $\mathbb{C} \to \mathbb{C}$: it is $\varphi_2(z)$ for
$\operatorname{Im} z > 0$ and $0$ for $\operatorname{Im} z \le 0$. -/
@[expose] public def φ₂₄₂'' (z : ℂ) : ℂ := if hz : 0 < z.im then φ₂₄₂ ⟨z, hz⟩ else 0

/-- For $z \in \mathbb{H}$, the extension `φ₂₄''` takes the value $\varphi(z)$ at $z$. -/
@[simp] public lemma φ₂₄''_coe (z : ℍ) : φ₂₄'' (z : ℂ) = φ₂₄ z := by
  simp [φ₂₄'', UpperHalfPlane.im_pos z]

/-- For $z \in \mathbb{H}$, the extension `φ₂₄₁''` takes the value $\varphi_1(z)$ at $z$. -/
@[simp] public lemma φ₂₄₁''_coe (z : ℍ) : φ₂₄₁'' (z : ℂ) = φ₂₄₁ z := by
  simp [φ₂₄₁'', UpperHalfPlane.im_pos z]

/-- For $z \in \mathbb{H}$, the extension `φ₂₄₂''` takes the value $\varphi_2(z)$ at $z$. -/
@[simp] public lemma φ₂₄₂''_coe (z : ℍ) : φ₂₄₂'' (z : ℂ) = φ₂₄₂ z := by
  simp [φ₂₄₂'', UpperHalfPlane.im_pos z]

/-- For $z \in \mathbb{H}$, $\varphi(z) = -F_{24}(z) / \Delta(z)^2$ ([Lee, (5)]). -/
public theorem φ₂₄_eq_neg_F₂₄_div (z : ℍ) : φ₂₄ z = -F₂₄ z / Δ z ^ 2 := by
  unfold φ₂₄ F₂₄
  ring

/-- `F₂₄ = -Δ² φ₂₄` on the upper half-plane ([Lee, (5)]). -/
private theorem F₂₄_eq_neg_Delta_sq_mul_φ₂₄ (z : ℍ) : F₂₄ z = -(Δ z ^ 2 * φ₂₄ z) := by
  have hΔ : Δ z ≠ 0 := ModularForm.discriminant_ne_zero z
  rw [φ₂₄_eq_neg_F₂₄_div]
  field_simp

/-! ### Translation invariance -/

/-- `F₂₄` is `1`-periodic. -/
private theorem F₂₄_periodic (z : ℍ) : F₂₄ ((1 : ℝ) +ᵥ z) = F₂₄ z := by
  simp only [F₂₄, E₂_periodic, E₄_periodic, E₆_periodic]

/-- $\varphi$ is $1$-periodic: $\varphi(z + 1) = \varphi(z)$ for $z \in \mathbb{H}$. -/
public theorem φ₂₄_periodic (z : ℍ) : φ₂₄ ((1 : ℝ) +ᵥ z) = φ₂₄ z := by
  simp only [φ₂₄, E₂_periodic, E₄_periodic, E₆_periodic, Δ_periodic]

/-- $\varphi_1$ is $1$-periodic: $\varphi_1(z + 1) = \varphi_1(z)$ for $z \in \mathbb{H}$. -/
public theorem φ₂₄₁_periodic (z : ℍ) : φ₂₄₁ ((1 : ℝ) +ᵥ z) = φ₂₄₁ z := by
  simp only [φ₂₄₁, E₂_periodic, E₄_periodic, E₆_periodic, Δ_periodic]

/-- $\varphi_2$ is $1$-periodic: $\varphi_2(z + 1) = \varphi_2(z)$ for $z \in \mathbb{H}$. -/
public theorem φ₂₄₂_periodic (z : ℍ) : φ₂₄₂ ((1 : ℝ) +ᵥ z) = φ₂₄₂ z := by
  simp only [φ₂₄₂, E₄_periodic, E₆_periodic, Δ_periodic]

/-! ### The quasimodularity relation -/

/-- The algebraic identity behind [CKMRV, (2.2)]: substitute the `S`-transforms of `E₂`, `E₄`,
`E₆` and `Δ` (with `c = -6i/π`) into the numerator of `φ`. -/
private lemma S_transform_aux (z a b e d c : ℂ) (hz : z ≠ 0) (hd : d ≠ 0) :
    z ^ 8 * (((25 * (z ^ 4 * b) ^ 4 - 49 * (z ^ 6 * e) ^ 2 * (z ^ 4 * b)) +
        48 * (z ^ 6 * e) * (z ^ 4 * b) ^ 2 * (z ^ 2 * (a + c / z)) +
        (-49 * (z ^ 4 * b) ^ 3 + 25 * (z ^ 6 * e) ^ 2) * (z ^ 2 * (a + c / z)) ^ 2) /
        (z ^ 12 * d) ^ 2) =
      ((25 * b ^ 4 - 49 * e ^ 2 * b) + 48 * e * b ^ 2 * a + (-49 * b ^ 3 + 25 * e ^ 2) * a ^ 2) /
          d ^ 2 +
        c * (48 * e * b ^ 2 + 2 * (-49 * b ^ 3 + 25 * e ^ 2) * a) / d ^ 2 / z +
        c ^ 2 * (-49 * b ^ 3 + 25 * e ^ 2) / d ^ 2 / z ^ 2 := by
  field_simp
  ring

/-- The `S`-transformation of `E₂` in the form used here:
`E₂(-1/z) = z² (E₂(z) + (-6i/π) / z)`. -/
private lemma E₂_S_transform' (z : ℍ) :
    E2 (ModularGroup.S • z) = (z : ℂ) ^ 2 * (E2 z + -(6 * I / π) / z) := by
  have hc : (6 : ℂ) / (π * I) = -(6 * I / π) := by
    rw [mul_comm (π : ℂ) I, ← div_div, div_eq_mul_inv (6 : ℂ) I, Complex.inv_I]
    ring
  rw [E₂_S_transform, ← hc, div_div]

/-- The quasimodularity relation of $\varphi$ [CKMRV, (2.2)]: for $z \in \mathbb{H}$,
$z^8 \varphi(-1/z) = \varphi(z) + \varphi_1(z)/z + \varphi_2(z)/z^2$. -/
public theorem φ₂₄_S_transform (z : ℍ) :
    (z : ℂ) ^ 8 * φ₂₄ (ModularGroup.S • z) =
      φ₂₄ z + φ₂₄₁ z / z + φ₂₄₂ z / (z : ℂ) ^ 2 := by
  have hc2 : (-(6 * I / π) : ℂ) ^ 2 = -36 / (π : ℂ) ^ 2 := by
    rw [neg_sq, div_pow, mul_pow, I_sq]
    ring
  unfold φ₂₄
  rw [E₂_S_transform', E₄_S_transform, E₆_S_transform, Δ_S_transform,
    S_transform_aux _ _ _ _ _ _ (ne_zero z) (ModularForm.discriminant_ne_zero z), hc2]
  unfold φ₂₄₁ φ₂₄₂
  ring

/-- The quasimodularity relation of `φ` [CKMRV, (2.2)] as a weight `-8` slash action:
`(φ ∣[-8] S)(z) = φ(z) + φ₁(z)/z + φ₂(z)/z²`. -/
private theorem φ₂₄_slash_S (z : ℍ) :
    (φ₂₄ ∣[(-8 : ℤ)] ModularGroup.S) z = φ₂₄ z + φ₂₄₁ z / z + φ₂₄₂ z / (z : ℂ) ^ 2 := by
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_S, neg_neg, zpow_ofNat,
    mul_comm (φ₂₄ (ModularGroup.S • z)), φ₂₄_S_transform]

/-- The quasimodularity relation for $F_{24} = -\Delta^2 \varphi$ (weight $16$): for
$z \in \mathbb{H}$,

$$F_{24}(-1/z) = z^{16}F_{24}(z) - z^{15}\Delta(z)^2\varphi_1(z) - z^{14}\Delta(z)^2\varphi_2(z).$$
-/
public theorem F₂₄_S_transform (z : ℍ) :
    F₂₄ (ModularGroup.S • z) =
      (z : ℂ) ^ 16 * F₂₄ z - (z : ℂ) ^ 15 * Δ z ^ 2 * φ₂₄₁ z -
        (z : ℂ) ^ 14 * Δ z ^ 2 * φ₂₄₂ z := by
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  have h := φ₂₄_S_transform z
  rw [F₂₄_eq_neg_Delta_sq_mul_φ₂₄, F₂₄_eq_neg_Delta_sq_mul_φ₂₄, Δ_S_transform]
  calc -(((z : ℂ) ^ 12 * Δ z) ^ 2 * φ₂₄ (ModularGroup.S • z))
        = -((z : ℂ) ^ 16 * Δ z ^ 2) * ((z : ℂ) ^ 8 * φ₂₄ (ModularGroup.S • z)) := by ring
    _ = -((z : ℂ) ^ 16 * Δ z ^ 2) * (φ₂₄ z + φ₂₄₁ z / z + φ₂₄₂ z / (z : ℂ) ^ 2) := by rw [h]
    _ = _ := by
      field_simp
      ring

/-- The quasimodularity relation on the imaginary axis [CKMRV, (2.8)]: for $t > 0$,
$t^{10} \varphi(i/t) = t^2 \varphi(it) - i t\, \varphi_1(it) - \varphi_2(it)$, written with the
extensions `φ₂₄''`, `φ₂₄₁''`, `φ₂₄₂''`. -/
public theorem φ₂₄''_I_div {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ 10 * φ₂₄'' (I / t) =
      (t : ℂ) ^ 2 * φ₂₄'' (I * t) - I * t * φ₂₄₁'' (I * t) - φ₂₄₂'' (I * t) := by
  set z : ℍ := ⟨I * t, by simp [ht]⟩
  have hzc : (z : ℂ) = I * t := rfl
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hw : (I * t : ℂ) ≠ 0 := mul_ne_zero I_ne_zero ht0
  have hS : ((ModularGroup.S • z : ℍ) : ℂ) = I / t := by
    rw [coe_S_smul, hzc, div_eq_div_iff hw ht0]
    linear_combination (-(t : ℂ)) * I_sq
  have h1 : φ₂₄'' (I / t) = φ₂₄ (ModularGroup.S • z) := by rw [← hS, φ₂₄''_coe]
  have h2 : φ₂₄'' (I * t) = φ₂₄ z := φ₂₄''_coe z
  have h3 : φ₂₄₁'' (I * t) = φ₂₄₁ z := φ₂₄₁''_coe z
  have h4 : φ₂₄₂'' (I * t) = φ₂₄₂ z := φ₂₄₂''_coe z
  rw [h1, h2, h3, h4]
  have h := φ₂₄_S_transform z
  rw [hzc] at h
  have h' : (I * t : ℂ) ^ 10 * φ₂₄ (ModularGroup.S • z) =
      (I * t : ℂ) ^ 2 * φ₂₄ z + (I * t) * φ₂₄₁ z + φ₂₄₂ z := by
    calc (I * t : ℂ) ^ 10 * φ₂₄ (ModularGroup.S • z)
          = (I * t : ℂ) ^ 2 * ((I * t : ℂ) ^ 8 * φ₂₄ (ModularGroup.S • z)) := by ring
      _ = (I * t : ℂ) ^ 2 * (φ₂₄ z + φ₂₄₁ z / (I * t) + φ₂₄₂ z / (I * t) ^ 2) := by rw [h]
      _ = _ := by
        field_simp
  have hw2 : (I * t : ℂ) ^ 2 = -(t : ℂ) ^ 2 := by
    rw [mul_pow, I_sq]
    ring
  have hw10 : (I * t : ℂ) ^ 10 = -(t : ℂ) ^ 10 := by
    rw [show (I * t : ℂ) ^ 10 = ((I * t : ℂ) ^ 2) ^ 5 by ring, hw2]
    ring
  rw [hw10, hw2] at h'
  linear_combination -h'

/-! ### Holomorphy -/

/-- $F_{24}$ is holomorphic on the upper half-plane $\mathbb{H}$. -/
public theorem F₂₄_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F₂₄ := by
  have h2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) E2 := E2_mdifferentiable
  have h4 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (E₄ : ℍ → ℂ) := E₄.holo'
  have h6 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (E₆ : ℍ → ℂ) := E₆.holo'
  have hF : F₂₄ = 49 * E2 ^ 2 * (E₄ : ℍ → ℂ) ^ 3 - 25 * E2 ^ 2 * (E₆ : ℍ → ℂ) ^ 2 -
      48 * E2 * (E₄ : ℍ → ℂ) ^ 2 * (E₆ : ℍ → ℂ) - 25 * (E₄ : ℍ → ℂ) ^ 4 +
      49 * (E₄ : ℍ → ℂ) * (E₆ : ℍ → ℂ) ^ 2 := by
    funext z
    simp only [F₂₄, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.ofNat_apply]
  rw [hF]
  fun_prop

/-- $\varphi$ is holomorphic on the upper half-plane $\mathbb{H}$. -/
public theorem φ₂₄_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ₂₄ := by
  have hφ : φ₂₄ = (-F₂₄) / (Δ : ℍ → ℂ) ^ 2 := by
    funext z
    rw [φ₂₄_eq_neg_F₂₄_div]
    rfl
  rw [hφ]
  exact F₂₄_mdifferentiable.neg.div (Δ_mdifferentiable.pow 2)
    fun z => pow_ne_zero 2 (ModularForm.discriminant_ne_zero z)

/-! ### Realness on the imaginary axis -/

/-- $F_{24}(it)$ is real for every $t > 0$. -/
public theorem F₂₄_imag_axis_real : ResToImagAxis.Real F₂₄ := by
  intro t ht
  simp only [Function.resToImagAxis, ht, ↓reduceDIte]
  rw [← Complex.conj_eq_iff_im]
  simp only [F₂₄, map_add, map_sub, map_mul, map_pow, map_ofNat,
    E₂_imag_axis_real.conj_apply ht, E₄_imag_axis_real.conj_apply ht,
    E₆_imag_axis_real.conj_apply ht]

/-- $\varphi(it)$ is real for every $t > 0$. -/
public theorem φ₂₄_imag_axis_real : ResToImagAxis.Real φ₂₄ := by
  intro t ht
  simp only [Function.resToImagAxis, ht, ↓reduceDIte]
  rw [← Complex.conj_eq_iff_im]
  simp only [φ₂₄, map_div₀, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
    E₂_imag_axis_real.conj_apply ht, E₄_imag_axis_real.conj_apply ht,
    E₆_imag_axis_real.conj_apply ht, Delta_imag_axis_real.conj_apply ht]

/-- $\varphi_2(it)$ is real for every $t > 0$. -/
public theorem φ₂₄₂_imag_axis_real : ResToImagAxis.Real φ₂₄₂ := by
  intro t ht
  simp only [Function.resToImagAxis, ht, ↓reduceDIte]
  rw [← Complex.conj_eq_iff_im]
  simp only [φ₂₄₂, map_div₀, map_add, map_mul, map_pow, map_neg, map_ofNat,
    Complex.conj_ofReal, E₄_imag_axis_real.conj_apply ht, E₆_imag_axis_real.conj_apply ht,
    Delta_imag_axis_real.conj_apply ht]

/-- $i\,\varphi_1(it)$ is real for every $t > 0$ (so $\varphi_1$ is purely imaginary on the
imaginary axis). -/
public theorem I_mul_φ₂₄₁_imag_axis_real : ResToImagAxis.Real (fun z => I * φ₂₄₁ z) := by
  intro t ht
  simp only [Function.resToImagAxis, ht, ↓reduceDIte]
  rw [← Complex.conj_eq_iff_im]
  simp only [φ₂₄₁, map_div₀, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, E₂_imag_axis_real.conj_apply ht,
    E₄_imag_axis_real.conj_apply ht, E₆_imag_axis_real.conj_apply ht,
    Delta_imag_axis_real.conj_apply ht]
  ring

/-- `φ₂₄''(it)` is real for `t > 0`. -/
private theorem im_φ₂₄''_I_mul {t : ℝ} (ht : 0 < t) : (φ₂₄'' (I * t)).im = 0 := by
  have h := φ₂₄_imag_axis_real t ht
  simp only [Function.resToImagAxis, ht, ↓reduceDIte] at h
  rw [← φ₂₄''_coe] at h
  exact h

/-- For $t > 0$, the extension `φ₂₄''` is real at $i/t$: $\operatorname{Im} \varphi(i/t) = 0$. -/
public theorem im_φ₂₄''_I_div {t : ℝ} (ht : 0 < t) : (φ₂₄'' (I / t)).im = 0 := by
  have h := im_φ₂₄''_I_mul (one_div_pos.mpr ht)
  rwa [Complex.ofReal_div, Complex.ofReal_one, mul_one_div] at h

end

end MathlibExt.Geometry.SpherePacking.Dim24
