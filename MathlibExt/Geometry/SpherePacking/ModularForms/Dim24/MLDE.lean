/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`SpherePacking/ModularForms/FG/Basic.lean`
(Sphere-Packing-Lean, https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean, at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef):
Copyright (c) the Sphere-Packing-Lean contributors; the source file carries no copyright line
or author list of its own.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Changes made: ported to Lean 4.36 and Mathlib v4.36.0, moved into the `MathlibExt` namespace,
and adapted the statements and proofs to this file and to the current Mathlib API.
-/

module

public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.Extremal
public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.Phi
public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.Psi
import MathlibExt.NumberTheory.ModularForms.Discriminant.QExpansionCoeffTwo
import MathlibExt.NumberTheory.ModularForms.ThetaConstants.LevelOneTwoIdentities

/-!
# Modular linear differential equations for `F₂₄` and `G₂₄`

Lee proves the 24-dimensional sphere packing inequalities from modular linear differential
equations satisfied by the numerators `F = F₂₄` (weight `16`, depth `2`) and `G = G₂₄`
(weight `14`, level `2`) of the kernels `φ = -F/Δ²` and `ψ_S = -G/Δ²` [Lee, §6]:

* `∂₁₄ F = 6706022400 X₆,₁ X₁₂,₁` [Lee, (62)],
* `∂₁₆ ∂₁₄ F = (14/9) E₄ F + 5486745600 Δ X₈,₂` [Lee, (64)],
* `∂₁₆ ∂₁₄ G = (14/9) E₄ G` [Lee, (65)],
* `∂₃₀ L₁,₀ = 5486745600 Δ X₈,₂ G` for `L₁,₀ = (D F) G - F (D G)` [Lee, (66)].

Here `∂ₖ = serreDerivative k` is the Serre derivative. The identities are proved pointwise: we
differentiate the polynomials in `E₂`, `E₄`, `E₆`, `H₂`, `H₄` defining `F₂₄`, `G₂₄`, `X₆,₁`,
`X₁₂,₁` with the `HasDerivAt` calculus, one form at a time.

## Main definitions

* `serreDG₂₄`: the explicit form `∂₁₄ G = (7/3) H₂⁵ (H₂³ + 4 H₂² H₄ + 6 H₂ H₄² + 4 H₄³)`.
* `L₁₀₂₄`: the Wronskian-type combination `L₁,₀ = (D F₂₄) G₂₄ - F₂₄ (D G₂₄)`.

## Main statements

* `D_F₂₄`, `D_G₂₄`: the derivatives of `F₂₄` and `G₂₄`.
* `serre_D_F₂₄`: [Lee, (62)].
* `MLDE_F₂₄`, `MLDE_G₂₄`: [Lee, (64)] and [Lee, (65)].
* `L₁₀₂₄_eq`: `L₁,₀ = (∂₁₄ F) G - F (∂₁₄ G)`.
* `serre_D_L₁₀₂₄`: [Lee, (66)].

## References

* [Lee] S. Lee, *Algebraic proof of modular form inequalities for optimal sphere packings*,
  arXiv:2406.14659, Section 6.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24
open ModularForm (E₄ E₆)
open Derivative
open EisensteinSeries

open MathlibExt.Discriminant MathlibExt.ImaginaryAxis MathlibExt.Quasimodular
  MathlibExt.SerreDerivative MathlibExt.ThetaConstants

open UpperHalfPlane hiding I
open Complex

open scoped Real ModularForm Manifold Derivative

noncomputable section

/-- The function $z \mapsto \tfrac73 H_2(z)^5 s(z)$ on $\mathbb{H}$, with
$s(z) = H_2(z)^3 + 4 H_2(z)^2 H_4(z) + 6 H_2(z) H_4(z)^2 + 4 H_4(z)^3$, where
$H_2 = \Theta_2^4$ and $H_4 = \Theta_4^4$; `serre_D_G₂₄` states that it equals the weight-14
Serre derivative $\partial_{14} G_{24}$. -/
@[expose] public def serreDG₂₄ (z : ℍ) : ℂ :=
  7 / 3 * H₂ z ^ 5 * (H₂ z ^ 3 + 4 * H₂ z ^ 2 * H₄ z + 6 * H₂ z * H₄ z ^ 2 + 4 * H₄ z ^ 3)

/-- The function $L_{1,0} = (DF_{24})\,G_{24} - F_{24}\,(DG_{24})$ on $\mathbb{H}$ of [Lee, §6]
(weight $32$), where $D = \frac{1}{2\pi i}\frac{d}{dz}$. -/
@[expose] public def L₁₀₂₄ : ℍ → ℂ := D F₂₄ * G₂₄ - F₂₄ * D G₂₄

/-- `Δ = (E₄³ - E₆²) / 1728` at a point. -/
private lemma Δ_apply_eq (z : ℍ) : Δ z = (E₄ z ^ 3 - E₆ z ^ 2) / 1728 :=
  ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z

/-- `E₄ = H₂² + H₂ H₄ + H₄²` at a point. -/
private lemma E₄_apply_eq_theta (z : ℍ) : E₄ z = H₂ z ^ 2 + H₂ z * H₄ z + H₄ z ^ 2 :=
  congrFun E₄_eq_thetaE4 z

/-! ### The derivatives of `F₂₄` and `G₂₄` -/

/-- For $z \in \mathbb{H}$,
$(DF_{24})(z) = \tfrac76 E_2(z) F_{24}(z) + 6706022400\,X_{6,1}(z)\,X_{12,1}(z)$, where
$D = \frac{1}{2\pi i}\frac{d}{dz}$. -/
public theorem D_F₂₄ (z : ℍ) :
    D F₂₄ z = 7 / 6 * E2 z * F₂₄ z + 6706022400 * X₆₁ z * X₁₂₁ z := by
  have h2 := hasDerivAt_E₂ z
  have h4 := hasDerivAt_E₄ z
  have h6 := hasDerivAt_E₆ z
  have h := (((((((h2.pow 2).const_mul 49).mul (h4.pow 3)).sub
    (((h2.pow 2).const_mul 25).mul (h6.pow 2))).sub
    ((((h2.const_mul 48).mul (h4.pow 2))).mul h6)).sub
    ((h4.pow 4).const_mul 25)).add ((h4.const_mul 49).mul (h6.pow 2)))
  simp only [Pi.pow_apply, Pi.mul_apply, ofComplex_apply, Nat.cast_ofNat, Nat.reduceSub,
    pow_one] at h
  exact D_eq_of_hasDerivAt (F := F₂₄) (h.congr_deriv (by unfold F₂₄ X₆₁ X₁₂₁; ring))

/-- For $z \in \mathbb{H}$, $(DG_{24})(z) = \tfrac76 E_2(z) G_{24}(z) + s(z)$, where
$D = \frac{1}{2\pi i}\frac{d}{dz}$ and
$s = \tfrac73 H_2^5 (H_2^3 + 4 H_2^2 H_4 + 6 H_2 H_4^2 + 4 H_4^3)$ is `serreDG₂₄`. -/
public theorem D_G₂₄ (z : ℍ) : D G₂₄ z = 7 / 6 * E2 z * G₂₄ z + serreDG₂₄ z := by
  have h2 := hasDerivAt_H₂ z
  have h4 := hasDerivAt_H₄ z
  have h := (h2.pow 5).mul ((((h2.pow 2).const_mul 2).add ((h2.const_mul 7).mul h4)).add
    ((h4.pow 2).const_mul 7))
  simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply, ofComplex_apply, Nat.cast_ofNat,
    Nat.reduceSub, pow_one] at h
  exact D_eq_of_hasDerivAt (F := G₂₄) (h.congr_deriv (by unfold G₂₄ serreDG₂₄; ring))

/-- [Lee, (62)] at a point: for $z \in \mathbb{H}$,
$(\partial_{14} F_{24})(z) = 6706022400\,X_{6,1}(z)\,X_{12,1}(z)$, where
$\partial_k F = DF - \tfrac{k}{12} E_2 F$ is the Serre derivative and
$D = \frac{1}{2\pi i}\frac{d}{dz}$. -/
public theorem serre_D_F₂₄_apply (z : ℍ) :
    serreDerivative 14 F₂₄ z = 6706022400 * X₆₁ z * X₁₂₁ z := by
  rw [serreDerivative_apply, D_F₂₄]
  ring

/-- [Lee, (62)] $\partial_{14} F_{24} = 6706022400\,X_{6,1}\,X_{12,1}$ on $\mathbb{H}$, where
$\partial_k F = DF - \tfrac{k}{12} E_2 F$ is the Serre derivative and
$D = \frac{1}{2\pi i}\frac{d}{dz}$. -/
public theorem serre_D_F₂₄ : serreDerivative 14 F₂₄ = 6706022400 * X₆₁ * X₁₂₁ := by
  funext z
  rw [serre_D_F₂₄_apply]
  rfl

/-- $\partial_{14} G_{24} = \tfrac73 H_2^5 (H_2^3 + 4 H_2^2 H_4 + 6 H_2 H_4^2 + 4 H_4^3)$ on
$\mathbb{H}$ (the function `serreDG₂₄`), where $\partial_k F = DF - \tfrac{k}{12} E_2 F$ is the
Serre derivative and $D = \frac{1}{2\pi i}\frac{d}{dz}$. -/
public theorem serre_D_G₂₄ : serreDerivative 14 G₂₄ = serreDG₂₄ := by
  funext z
  rw [serreDerivative_apply, D_G₂₄]
  ring

/-! ### The second-order equations -/

/-- [Lee, (64)] `∂₁₆ ∂₁₄ F₂₄ = (14/9) E₄ F₂₄ + 5486745600 Δ X₈,₂`, at a point. -/
private theorem MLDE_F₂₄_apply (z : ℍ) :
    serreDerivative 16 (serreDerivative 14 F₂₄) z = 14 / 9 * E₄ z * F₂₄ z + 5486745600 * Δ z * X₈₂ z
        := by
  have hfun : serreDerivative 14 F₂₄ = fun w => 6706022400 * X₆₁ w * X₁₂₁ w :=
    funext serre_D_F₂₄_apply
  have h := ((hasDerivAt_X₆₁ z).const_mul 6706022400).mul (hasDerivAt_X₁₂₁ z)
  simp only [ofComplex_apply] at h
  have hD : D (serreDerivative 14 F₂₄) z = 6706022400 * ((E₄ z ^ 2 - 2 * E2 z * E₆ z +
      E2 z ^ 2 * E₄ z) / 1728 * X₁₂₁ z + X₆₁ z * (2 * X₆₁ z * X₈₁ z)) := by
    rw [hfun]
    exact D_eq_of_hasDerivAt (h.congr_deriv (by ring))
  rw [serreDerivative_apply, hD, hfun, Δ_apply_eq]
  unfold F₂₄ X₆₁ X₁₂₁ X₈₁ X₈₂
  ring

/-- [Lee, (64)]
$\partial_{16} \partial_{14} F_{24} = \tfrac{14}{9} E_4 F_{24} + 5486745600\,\Delta\,X_{8,2}$
on $\mathbb{H}$, where $\partial_k F = DF - \tfrac{k}{12} E_2 F$ is the Serre derivative and
$D = \frac{1}{2\pi i}\frac{d}{dz}$. -/
public theorem MLDE_F₂₄ :
    serreDerivative 16 (serreDerivative 14 F₂₄) =
      14 * 9⁻¹ * (E₄ : ℍ → ℂ) * F₂₄ + 5486745600 * Δ * X₈₂ := by
  funext z
  rw [MLDE_F₂₄_apply]
  change _ = 14 * 9⁻¹ * E₄ z * F₂₄ z + 5486745600 * Δ z * X₈₂ z
  ring

/-- [Lee, (65)] at a point: for $z \in \mathbb{H}$,
$(\partial_{16} \partial_{14} G_{24})(z) = \tfrac{14}{9} E_4(z)\,G_{24}(z)$, where
$\partial_k F = DF - \tfrac{k}{12} E_2 F$ is the Serre derivative and
$D = \frac{1}{2\pi i}\frac{d}{dz}$. -/
public theorem MLDE_G₂₄_apply (z : ℍ) :
    serreDerivative 16 (serreDerivative 14 G₂₄) z = 14 / 9 * E₄ z * G₂₄ z := by
  have h2 := hasDerivAt_H₂ z
  have h4 := hasDerivAt_H₄ z
  have h := (((h2.pow 5).const_mul (7 / 3)).mul (((((h2.pow 3).add
    (((h2.pow 2).const_mul 4).mul h4)).add ((h2.const_mul 6).mul (h4.pow 2))).add
    ((h4.pow 3).const_mul 4))))
  simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply, ofComplex_apply, Nat.cast_ofNat,
    Nat.reduceSub, pow_one] at h
  have hD : D serreDG₂₄ z = 14 / 9 * H₂ z ^ 5 * (2 * E2 z * (H₂ z ^ 3 + 4 * H₂ z ^ 2 * H₄ z +
      6 * H₂ z * H₄ z ^ 2 + 4 * H₄ z ^ 3) + 2 * H₂ z ^ 4 + 9 * H₂ z ^ 3 * H₄ z +
      16 * H₂ z ^ 2 * H₄ z ^ 2 + 14 * H₂ z * H₄ z ^ 3 + 7 * H₄ z ^ 4) :=
    D_eq_of_hasDerivAt (F := serreDG₂₄) (h.congr_deriv (by ring))
  rw [serre_D_G₂₄, serreDerivative_apply, hD, E₄_apply_eq_theta]
  unfold serreDG₂₄ G₂₄
  ring

/-- [Lee, (65)] $\partial_{16} \partial_{14} G_{24} = \tfrac{14}{9} E_4 G_{24}$ on $\mathbb{H}$,
where $\partial_k F = DF - \tfrac{k}{12} E_2 F$ is the Serre derivative and
$D = \frac{1}{2\pi i}\frac{d}{dz}$. -/
public theorem MLDE_G₂₄ : serreDerivative 16 (serreDerivative 14 G₂₄) = 14 * 9⁻¹ * (E₄
    : ℍ → ℂ) * G₂₄ := by
  funext z
  rw [MLDE_G₂₄_apply]
  change _ = 14 * 9⁻¹ * E₄ z * G₂₄ z
  ring

/-! ### The Wronskian `L₁,₀` -/

/-- $L_{1,0} = (\partial_{14} F_{24})\,G_{24} - F_{24}\,(\partial_{14} G_{24})$ on $\mathbb{H}$,
where $\partial_k F = DF - \tfrac{k}{12} E_2 F$ is the Serre derivative and
$D = \frac{1}{2\pi i}\frac{d}{dz}$. -/
public theorem L₁₀₂₄_eq : L₁₀₂₄ = serreDerivative 14 F₂₄ * G₂₄ - F₂₄ * serreDerivative 14 G₂₄ := by
  funext z
  change D F₂₄ z * G₂₄ z - F₂₄ z * D G₂₄ z =
    serreDerivative 14 F₂₄ z * G₂₄ z - F₂₄ z * serreDerivative 14 G₂₄ z
  rw [serreDerivative_apply, serreDerivative_apply]
  ring

/-- The function $L_{1,0} = (DF_{24})\,G_{24} - F_{24}\,(DG_{24})$ is holomorphic on
$\mathbb{H}$. -/
public theorem L₁₀₂₄_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) L₁₀₂₄ :=
  ((normalizedDerivOfComplex_mdifferentiable F₂₄_mdifferentiable).mul G₂₄_mdifferentiable).sub
    (F₂₄_mdifferentiable.mul (normalizedDerivOfComplex_mdifferentiable G₂₄_mdifferentiable))

/-- [Lee, (66)] $\partial_{30} L_{1,0} = 5486745600\,\Delta\,X_{8,2}\,G_{24}$ on $\mathbb{H}$, where
$L_{1,0} = (DF_{24})\,G_{24} - F_{24}\,(DG_{24})$, $\partial_k F = DF - \tfrac{k}{12} E_2 F$ is the
Serre derivative and $D = \frac{1}{2\pi i}\frac{d}{dz}$. -/
public theorem serre_D_L₁₀₂₄ : serreDerivative 30 L₁₀₂₄ = 5486745600 * Δ * X₈₂ * G₂₄ := by
  have hF := F₂₄_mdifferentiable
  have hG := G₂₄_mdifferentiable
  have hA : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (serreDerivative 14 F₂₄) := serreDerivative_mdifferentiable _
      hF
  have hB : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (serreDerivative 14 G₂₄) := serreDerivative_mdifferentiable _
      hG
  have h1 := serreDerivative_mul 16 14 hA hG
  have h2 := serreDerivative_mul 14 16 hF hB
  have h3 := serreDerivative_sub 30 (hA.mul hG) (hF.mul hB)
  rw [show (16 : ℂ) + 14 = 30 by norm_num] at h1
  rw [show (14 : ℂ) + 16 = 30 by norm_num] at h2
  rw [L₁₀₂₄_eq, h3, h1, h2]
  funext z
  change serreDerivative 16 (serreDerivative 14 F₂₄) z * G₂₄ z + serreDerivative 14 F₂₄ z *
      serreDerivative 14 G₂₄ z -
      (serreDerivative 14 F₂₄ z * serreDerivative 14 G₂₄ z + F₂₄ z * serreDerivative 16
          (serreDerivative 14 G₂₄) z) =
    5486745600 * Δ z * X₈₂ z * G₂₄ z
  rw [MLDE_F₂₄_apply, MLDE_G₂₄_apply]
  ring

end

end MathlibExt.Geometry.SpherePacking.Dim24
