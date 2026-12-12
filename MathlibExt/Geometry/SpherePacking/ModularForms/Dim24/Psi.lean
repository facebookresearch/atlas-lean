/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`SpherePacking/MagicFunction/b/PsiBounds.lean`
(Sphere-Packing-Lean, https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean, at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef):
Copyright (c) 2025 Sphere Packing in Lean contributors. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Sphere Packing in Lean contributors

Changes made: ported to Lean 4.36 and Mathlib v4.36.0, moved into the `MathlibExt` namespace,
and adapted the statements and proofs to this file and to the current Mathlib API.
-/

module

public import MathlibExt.NumberTheory.ModularForms.ImaginaryAxis.Restriction
public import MathlibExt.NumberTheory.ModularForms.Quasimodular.Eisenstein
public import MathlibExt.NumberTheory.ModularForms.ThetaConstants.SlashActions
public import MathlibExt.NumberTheory.ModularForms.Discriminant.Basic
public import MathlibExt.NumberTheory.ModularForms.ThetaConstants.JacobiIdentity
import MathlibExt.Tactic.FunPropExt

/-!
# The kernels `ψ` of the 24-dimensional magic function

Cohn, Kumar, Miller, Radchenko and Viazovska build the `-1` Fourier eigenfunction of their
24-dimensional magic function from the weakly holomorphic modular form of weight `-10` for `Γ(2)`
[CKMRV, (3.1)]

`ψ_I = (7 Θ₀₁²⁰ Θ₁₀⁸ + 7 Θ₀₁²⁴ Θ₁₀⁴ + 2 Θ₀₁²⁸) / Δ²`

and its slash translates `ψ_S = ψ_I ∣₋₁₀ S`, `ψ_T = ψ_I ∣₋₁₀ T` [CKMRV, (3.2)]. With
`H₂ = Θ₁₀⁴`, `H₃ = Θ₀₀⁴`, `H₄ = Θ₀₁⁴` these are

* `ψ_I = (7 H₄⁵ H₂² + 7 H₄⁶ H₂ + 2 H₄⁷) / Δ²`,
* `ψ_S = -(7 H₂⁵ H₄² + 7 H₂⁶ H₄ + 2 H₂⁷) / Δ²`,
* `ψ_T = (7 H₃⁵ H₂² - 7 H₃⁶ H₂ + 2 H₃⁷) / Δ²`.

We define them by these formulas and prove the slash relations of [CKMRV, (3.2)] from the
transformation laws of `H₂`, `H₃`, `H₄` and the Jacobi identity `H₃ = H₂ + H₄`.

## Main definitions

* `ψI₂₄`, `ψS₂₄`, `ψT₂₄`: the functions `ψ_I`, `ψ_S`, `ψ_T`.
* `ψI₂₄'`, `ψS₂₄'`, `ψT₂₄'`: their extensions to `ℂ` by `0` off the upper half-plane.
* `G₂₄ = H₂⁵ (2 H₂² + 7 H₂ H₄ + 7 H₄²)`, the holomorphic numerator `-Δ² ψ_S` (`G` in [Lee, §6]).

## Main statements

* `ψI₂₄_slash_S`, `ψS₂₄_slash_S`, `ψT₂₄_slash_S`, `ψI₂₄_slash_T`, `ψT₂₄_slash_T`,
  `ψS₂₄_slash_T`: the six weight `-10` slash relations under `S` and `T`.
* `ψI₂₄_eq_add`: `ψ_I = ψ_S + ψ_T`.
* `G₂₄_eq_neg_Delta_sq_mul_ψS₂₄`: `G₂₄ = -Δ² ψ_S`.
* `ψI₂₄'_I_mul`: `ψ_I(it) = -t¹⁰ ψ_S(i/t)`.
* `ψI₂₄_imag_axis_real`, `ψS₂₄_imag_axis_real`, `ψT₂₄_imag_axis_real`, `G₂₄_imag_axis_real`.
* `G₂₄_mdifferentiable`, `ψI₂₄_mdifferentiable`, `ψS₂₄_mdifferentiable`,
  `ψT₂₄_mdifferentiable`: holomorphy on `ℍ`.

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Section 3.
* [Lee] S. Lee, *Algebraic proof of modular form inequalities for optimal sphere packings*,
  arXiv:2406.14659, Section 6.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24
open scoped MathlibExt.FunPropExt

open MathlibExt.Discriminant MathlibExt.ImaginaryAxis MathlibExt.ThetaConstants
  MathlibExt.SlashGenerators

open UpperHalfPlane hiding I
open Complex ModularGroup

open scoped ModularForm MatrixGroups Manifold

noncomputable section

/-- The weakly holomorphic modular form of weight $-10$ for $\Gamma(2)$ of [CKMRV, (3.1)]: the
function on $\mathbb{H}$

$$\psi_I = \frac{7 H_4^5 H_2^2 + 7 H_4^6 H_2 + 2 H_4^7}{\Delta^2},$$

that is, $7 \Theta_{01}^{20} \Theta_{10}^8 + 7 \Theta_{01}^{24} \Theta_{10}^4 + 2 \Theta_{01}^{28}$
divided by $\Delta^2$, where $H_2 = \Theta_{10}^4$ and $H_4 = \Theta_{01}^4$ are fourth powers of
the Jacobi theta constants $\Theta_{10}(z) = \sum_{n \in \mathbb{Z}} e^{\pi i (n + 1/2)^2 z}$ and
$\Theta_{01}(z) = \sum_{n \in \mathbb{Z}} (-1)^n e^{\pi i n^2 z}$ (`H₂`, `H₄`), and $\Delta$ is
the modular discriminant. -/
@[expose] public def ψI₂₄ (z : ℍ) : ℂ :=
  (7 * H₄ z ^ 5 * H₂ z ^ 2 + 7 * H₄ z ^ 6 * H₂ z + 2 * H₄ z ^ 7) / Δ z ^ 2

/-- The function $\psi_S = \psi_I \mid_{-10} S$ on $\mathbb{H}$ of [CKMRV, (3.2)], defined by its
explicit formula

$$\psi_S = -\frac{7 H_2^5 H_4^2 + 7 H_2^6 H_4 + 2 H_2^7}{\Delta^2}$$

(the slash relation is `ψI₂₄_slash_S`). -/
@[expose] public def ψS₂₄ (z : ℍ) : ℂ :=
  -(7 * H₂ z ^ 5 * H₄ z ^ 2 + 7 * H₂ z ^ 6 * H₄ z + 2 * H₂ z ^ 7) / Δ z ^ 2

/-- The function $\psi_T = \psi_I \mid_{-10} T$ on $\mathbb{H}$ of [CKMRV, (3.2)], defined by its
explicit formula

$$\psi_T = \frac{7 H_3^5 H_2^2 - 7 H_3^6 H_2 + 2 H_3^7}{\Delta^2},$$

where $H_3 = \Theta_{00}^4$ with $\Theta_{00}(z) = \sum_{n \in \mathbb{Z}} e^{\pi i n^2 z}$ (`H₃`)
(the slash relation is `ψI₂₄_slash_T`). -/
@[expose] public def ψT₂₄ (z : ℍ) : ℂ :=
  (7 * H₃ z ^ 5 * H₂ z ^ 2 - 7 * H₃ z ^ 6 * H₂ z + 2 * H₃ z ^ 7) / Δ z ^ 2

/-- The holomorphic modular form $G_{24} = H_2^5 (2 H_2^2 + 7 H_2 H_4 + 7 H_4^2)$ of weight $14$
for $\Gamma(2)$, which equals $-\Delta^2 \psi_S$ (`G₂₄_eq_neg_Delta_sq_mul_ψS₂₄`); it is $G$ in
[Lee, §6]. -/
@[expose] public def G₂₄ (z : ℍ) : ℂ :=
  H₂ z ^ 5 * (2 * H₂ z ^ 2 + 7 * H₂ z * H₄ z + 7 * H₄ z ^ 2)

/-- The extension of `ψI₂₄` to a function $\mathbb{C} \to \mathbb{C}$: it is $\psi_I(z)$ for
$\operatorname{Im} z > 0$ and $0$ for $\operatorname{Im} z \le 0$. -/
@[expose] public def ψI₂₄' (z : ℂ) : ℂ := if hz : 0 < z.im then ψI₂₄ ⟨z, hz⟩ else 0

/-- The extension of `ψS₂₄` to a function $\mathbb{C} \to \mathbb{C}$: it is $\psi_S(z)$ for
$\operatorname{Im} z > 0$ and $0$ for $\operatorname{Im} z \le 0$. -/
@[expose] public def ψS₂₄' (z : ℂ) : ℂ := if hz : 0 < z.im then ψS₂₄ ⟨z, hz⟩ else 0

/-- The extension of `ψT₂₄` to a function $\mathbb{C} \to \mathbb{C}$: it is $\psi_T(z)$ for
$\operatorname{Im} z > 0$ and $0$ for $\operatorname{Im} z \le 0$. -/
@[expose] public def ψT₂₄' (z : ℂ) : ℂ := if hz : 0 < z.im then ψT₂₄ ⟨z, hz⟩ else 0

/-- For $z \in \mathbb{H}$, the extension `ψI₂₄'` takes the value $\psi_I(z)$ at $z$. -/
@[simp] public lemma ψI₂₄'_coe (z : ℍ) : ψI₂₄' (z : ℂ) = ψI₂₄ z := by
  simp [ψI₂₄', UpperHalfPlane.im_pos z]

/-- For $z \in \mathbb{H}$, the extension `ψS₂₄'` takes the value $\psi_S(z)$ at $z$. -/
@[simp] public lemma ψS₂₄'_coe (z : ℍ) : ψS₂₄' (z : ℂ) = ψS₂₄ z := by
  simp [ψS₂₄', UpperHalfPlane.im_pos z]

/-- `ψT₂₄'` agrees with `ψT₂₄` on the upper half-plane. -/
@[simp] private lemma ψT₂₄'_coe (z : ℍ) : ψT₂₄' (z : ℂ) = ψT₂₄ z := by
  simp [ψT₂₄', UpperHalfPlane.im_pos z]

/-- For $z \in \mathbb{H}$, $G_{24}(z) = -\Delta(z)^2 \psi_S(z)$. -/
public theorem G₂₄_eq_neg_Delta_sq_mul_ψS₂₄ (z : ℍ) : G₂₄ z = -(Δ z ^ 2 * ψS₂₄ z) := by
  have hΔ : Δ z ≠ 0 := ModularForm.discriminant_ne_zero z
  unfold G₂₄ ψS₂₄
  field_simp
  ring

/-- For $z \in \mathbb{H}$, $\psi_S(z) = -G_{24}(z) / \Delta(z)^2$. -/
public theorem ψS₂₄_eq_neg_G₂₄_div (z : ℍ) : ψS₂₄ z = -G₂₄ z / Δ z ^ 2 := by
  unfold G₂₄ ψS₂₄
  ring

/-- The Jacobi identity at a point: `H₃ = H₂ + H₄`. -/
private lemma H₃_eq (z : ℍ) : H₃ z = H₂ z + H₄ z := (congrFun jacobi_identity z).symm

/-- $\psi_I = \psi_S + \psi_T$ on $\mathbb{H}$. -/
public theorem ψI₂₄_eq_add : ψI₂₄ = ψS₂₄ + ψT₂₄ := by
  ext z
  simp only [Pi.add_apply, ψI₂₄, ψS₂₄, ψT₂₄, H₃_eq]
  ring

/-! ### Slash relations -/

/-- For $f : \mathbb{H} \to \mathbb{C}$ and $z \in \mathbb{H}$, the weight $-10$ slash action of
$S$ is $(f \mid_{-10} S)(z) = f(-1/z)\, z^{10}$. -/
public lemma slash_neg_ten_S_apply (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[(-10 : ℤ)] S) z = f (S • z) * (z : ℂ) ^ 10 := by
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_S, neg_neg, zpow_ofNat]

/-- `H₃(-1/z) = -z² H₃(z)`. -/
private lemma H₃_S_smul (z : ℍ) : H₃ (S • z) = -((z : ℂ) ^ 2 * H₃ z) := by
  have h := congrFun H₃_S_action z
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_S, zpow_neg, zpow_ofNat, Pi.neg_apply,
    mul_inv_eq_iff_eq_mul₀ (pow_ne_zero 2 (ne_zero z))] at h
  rw [h]
  ring

/-- `H₂(z + 1) = -H₂(z)`. -/
private lemma H₂_T_vadd (z : ℍ) : H₂ ((1 : ℝ) +ᵥ z) = -H₂ z := by
  simpa [modular_slash_T_apply] using congrFun H₂_T_action z

/-- `H₃(z + 1) = H₄(z)`. -/
private lemma H₃_T_vadd (z : ℍ) : H₃ ((1 : ℝ) +ᵥ z) = H₄ z := by
  simpa [modular_slash_T_apply] using congrFun H₃_T_action z

/-- `H₄(z + 1) = H₃(z)`. -/
private lemma H₄_T_vadd (z : ℍ) : H₄ ((1 : ℝ) +ᵥ z) = H₃ z := by
  simpa [modular_slash_T_apply] using congrFun H₄_T_action z

/-- The weight $-10$ slash action of $S$ sends $\psi_I$ to $\psi_S$: $\psi_I \mid_{-10} S = \psi_S$
[CKMRV, (3.2)]. -/
public theorem ψI₂₄_slash_S : ψI₂₄ ∣[(-10 : ℤ)] S = ψS₂₄ := by
  ext z
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  have hΔ : Δ z ≠ 0 := ModularForm.discriminant_ne_zero z
  rw [slash_neg_ten_S_apply]
  simp only [ψI₂₄, ψS₂₄, H₂_S_smul, H₄_S_smul, Δ_S_transform]
  field_simp
  ring

/-- The weight $-10$ slash action of $S$ sends $\psi_S$ to $\psi_I$:
$\psi_S \mid_{-10} S = \psi_I$. -/
public theorem ψS₂₄_slash_S : ψS₂₄ ∣[(-10 : ℤ)] S = ψI₂₄ := by
  ext z
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  have hΔ : Δ z ≠ 0 := ModularForm.discriminant_ne_zero z
  rw [slash_neg_ten_S_apply]
  simp only [ψI₂₄, ψS₂₄, H₂_S_smul, H₄_S_smul, Δ_S_transform]
  field_simp
  ring

/-- The weight $-10$ slash action of $S$ sends $\psi_T$ to $-\psi_T$:
$\psi_T \mid_{-10} S = -\psi_T$. -/
public theorem ψT₂₄_slash_S : ψT₂₄ ∣[(-10 : ℤ)] S = -ψT₂₄ := by
  ext z
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  have hΔ : Δ z ≠ 0 := ModularForm.discriminant_ne_zero z
  rw [slash_neg_ten_S_apply, Pi.neg_apply]
  simp only [ψT₂₄, H₂_S_smul, H₄_S_smul, Δ_S_transform, H₃_eq]
  field_simp
  ring

/-- The weight $-10$ slash action of $T$ sends $\psi_I$ to $\psi_T$: $\psi_I \mid_{-10} T = \psi_T$
[CKMRV, (3.2)]. -/
public theorem ψI₂₄_slash_T : ψI₂₄ ∣[(-10 : ℤ)] T = ψT₂₄ := by
  ext z
  rw [modular_slash_T_apply]
  simp only [ψI₂₄, ψT₂₄, H₂_T_vadd, H₄_T_vadd, Δ_periodic]
  ring

/-- The weight $-10$ slash action of $T$ sends $\psi_T$ to $\psi_I$:
$\psi_T \mid_{-10} T = \psi_I$. -/
public theorem ψT₂₄_slash_T : ψT₂₄ ∣[(-10 : ℤ)] T = ψI₂₄ := by
  ext z
  rw [modular_slash_T_apply]
  simp only [ψI₂₄, ψT₂₄, H₂_T_vadd, H₃_T_vadd, Δ_periodic]
  ring

/-- The weight $-10$ slash action of $T$ sends $\psi_S$ to $-\psi_S$:
$\psi_S \mid_{-10} T = -\psi_S$. -/
public theorem ψS₂₄_slash_T : ψS₂₄ ∣[(-10 : ℤ)] T = -ψS₂₄ := by
  ext z
  rw [modular_slash_T_apply, Pi.neg_apply]
  simp only [ψS₂₄, H₂_T_vadd, H₄_T_vadd, Δ_periodic, H₃_eq]
  ring

/-- For $t > 0$, $\psi_I(it) = -t^{10}\, \psi_S(i/t)$, written with the extensions `ψI₂₄'` and
`ψS₂₄'`. -/
public theorem ψI₂₄'_I_mul {t : ℝ} (ht : 0 < t) :
    ψI₂₄' (I * t) = -(t : ℂ) ^ 10 * ψS₂₄' (I / t) := by
  set z : ℍ := ⟨I * t, by simp [ht]⟩
  have hzc : (z : ℂ) = I * t := rfl
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hw : (I * t : ℂ) ≠ 0 := mul_ne_zero I_ne_zero ht0
  have hS : ((S • z : ℍ) : ℂ) = I / t := by
    rw [coe_S_smul, hzc, div_eq_div_iff hw ht0]
    linear_combination (-(t : ℂ)) * I_sq
  have h1 : ψS₂₄' (I / t) = ψS₂₄ (S • z) := by rw [← hS, ψS₂₄'_coe]
  have h2 : ψI₂₄' (I * t) = ψI₂₄ z := ψI₂₄'_coe z
  have h := congrFun ψS₂₄_slash_S z
  rw [slash_neg_ten_S_apply, hzc] at h
  have hw10 : (I * t : ℂ) ^ 10 = -(t : ℂ) ^ 10 := by
    rw [mul_pow, show I ^ 10 = (I ^ 2) ^ 5 by ring, I_sq]
    ring
  rw [h1, h2, ← h, hw10]
  ring

/-! ### Holomorphy -/

private lemma Δ_sq_ne_zero (z : ℍ) : ((Δ : ℍ → ℂ) ^ 2) z ≠ 0
    := pow_ne_zero 2 (ModularForm.discriminant_ne_zero z)

/-- $G_{24}$ is holomorphic on the upper half-plane $\mathbb{H}$. -/
public theorem G₂₄_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G₂₄ := by
  have h2 := mdifferentiable_H₂
  have h4 := mdifferentiable_H₄
  have hG : G₂₄ = H₂ ^ 5 * (2 * H₂ ^ 2 + 7 * H₂ * H₄ + 7 * H₄ ^ 2) := by
    funext z
    simp only [G₂₄, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.ofNat_apply]
  rw [hG]
  fun_prop

/-- $\psi_I$ is holomorphic on the upper half-plane $\mathbb{H}$. -/
public theorem ψI₂₄_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψI₂₄ := by
  have h2 := mdifferentiable_H₂
  have h4 := mdifferentiable_H₄
  have hψ : ψI₂₄ = (7 * H₄ ^ 5 * H₂ ^ 2 + 7 * H₄ ^ 6 * H₂ + 2 * H₄ ^ 7) / (Δ : ℍ → ℂ) ^ 2 := by
    funext z
    simp only [ψI₂₄, Pi.div_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.ofNat_apply]
  rw [hψ]
  exact MDifferentiable.div (by fun_prop) (Δ_mdifferentiable.pow 2) Δ_sq_ne_zero

/-- $\psi_S$ is holomorphic on the upper half-plane $\mathbb{H}$. -/
public theorem ψS₂₄_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψS₂₄ := by
  have hψ : ψS₂₄ = (-G₂₄) / (Δ : ℍ → ℂ) ^ 2 := by
    funext z
    rw [ψS₂₄_eq_neg_G₂₄_div]
    rfl
  rw [hψ]
  exact G₂₄_mdifferentiable.neg.div (Δ_mdifferentiable.pow 2) Δ_sq_ne_zero

/-- $\psi_T$ is holomorphic on the upper half-plane $\mathbb{H}$. -/
public theorem ψT₂₄_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψT₂₄ := by
  have h2 := mdifferentiable_H₂
  have h3 := mdifferentiable_H₃
  have hψ : ψT₂₄ = (7 * H₃ ^ 5 * H₂ ^ 2 - 7 * H₃ ^ 6 * H₂ + 2 * H₃ ^ 7) / (Δ : ℍ → ℂ) ^ 2 := by
    funext z
    simp only [ψT₂₄, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
      Pi.ofNat_apply]
  rw [hψ]
  exact MDifferentiable.div (by fun_prop) (Δ_mdifferentiable.pow 2) Δ_sq_ne_zero

/-! ### Realness on the imaginary axis -/

private lemma H₃_imag_axis_real : ResToImagAxis.Real H₃ := by
  rw [← jacobi_identity]
  exact H₂_imag_axis_real.add H₄_imag_axis_real

/-- $\psi_I(it)$ is real for every $t > 0$. -/
public theorem ψI₂₄_imag_axis_real : ResToImagAxis.Real ψI₂₄ := by
  intro t ht
  simp only [Function.resToImagAxis, ht, ↓reduceDIte]
  rw [← Complex.conj_eq_iff_im]
  simp only [ψI₂₄, map_div₀, map_add, map_mul, map_pow, map_ofNat,
    H₂_imag_axis_real.conj_apply ht, H₄_imag_axis_real.conj_apply ht,
    Delta_imag_axis_real.conj_apply ht]

/-- $\psi_S(it)$ is real for every $t > 0$. -/
public theorem ψS₂₄_imag_axis_real : ResToImagAxis.Real ψS₂₄ := by
  intro t ht
  simp only [Function.resToImagAxis, ht, ↓reduceDIte]
  rw [← Complex.conj_eq_iff_im]
  simp only [ψS₂₄, map_div₀, map_neg, map_add, map_mul, map_pow, map_ofNat,
    H₂_imag_axis_real.conj_apply ht, H₄_imag_axis_real.conj_apply ht,
    Delta_imag_axis_real.conj_apply ht]

/-- $\psi_T(it)$ is real for every $t > 0$. -/
public theorem ψT₂₄_imag_axis_real : ResToImagAxis.Real ψT₂₄ := by
  intro t ht
  simp only [Function.resToImagAxis, ht, ↓reduceDIte]
  rw [← Complex.conj_eq_iff_im]
  simp only [ψT₂₄, map_div₀, map_add, map_sub, map_mul, map_pow, map_ofNat,
    H₂_imag_axis_real.conj_apply ht, H₃_imag_axis_real.conj_apply ht,
    Delta_imag_axis_real.conj_apply ht]

/-- $G_{24}(it)$ is real for every $t > 0$. -/
public theorem G₂₄_imag_axis_real : ResToImagAxis.Real G₂₄ := by
  intro t ht
  simp only [Function.resToImagAxis, ht, ↓reduceDIte]
  rw [← Complex.conj_eq_iff_im]
  simp only [G₂₄, map_add, map_mul, map_pow, map_ofNat,
    H₂_imag_axis_real.conj_apply ht, H₄_imag_axis_real.conj_apply ht]

/-- For $t > 0$, the extension `ψI₂₄'` is real at $it$: $\operatorname{Im} \psi_I(it) = 0$. -/
public theorem im_ψI₂₄'_I_mul {t : ℝ} (ht : 0 < t) : (ψI₂₄' (I * t)).im = 0 := by
  have h := ψI₂₄_imag_axis_real t ht
  simp only [Function.resToImagAxis, ht, ↓reduceDIte] at h
  rw [← ψI₂₄'_coe] at h
  exact h

/-- `ψS₂₄'(it)` is real for `t > 0`. -/
private theorem im_ψS₂₄'_I_mul {t : ℝ} (ht : 0 < t) : (ψS₂₄' (I * t)).im = 0 := by
  have h := ψS₂₄_imag_axis_real t ht
  simp only [Function.resToImagAxis, ht, ↓reduceDIte] at h
  rw [← ψS₂₄'_coe] at h
  exact h

end

end MathlibExt.Geometry.SpherePacking.Dim24
