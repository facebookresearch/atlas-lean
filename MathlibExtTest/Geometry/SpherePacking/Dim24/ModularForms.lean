/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.Asymptotics
import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.Expansions
import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.HardInequality
import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.Phi
import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.Psi

/-! Tests for the modular forms, cusp asymptotics, `q`-expansions and inequalities behind the
24-dimensional magic function. -/

open MathlibExt.Geometry.SpherePacking.Dim24
open MathlibExt.ImaginaryAxis MathlibExt.QSeries
open UpperHalfPlane hiding I
open Complex Filter Topology
open Derivative
open scoped Real Manifold ModularForm MatrixGroups Derivative

-- The quasimodularity relation of `φ₂₄` under `S` [CKMRV, (2.2)].
example (z : ℍ) :
    (z : ℂ) ^ 8 * φ₂₄ (ModularGroup.S • z) = φ₂₄ z + φ₂₄₁ z / z + φ₂₄₂ z / (z : ℂ) ^ 2 :=
  φ₂₄_S_transform z

-- `ψ_I = ψ_S + ψ_T`, and `ψ_I ∣₋₁₀ S = ψ_S` [CKMRV, (3.2)].
example : ψI₂₄ = ψS₂₄ + ψT₂₄ := ψI₂₄_eq_add

example : ψI₂₄ ∣[(-10 : ℤ)] ModularGroup.S = ψS₂₄ := ψI₂₄_slash_S

-- The leading term of `F₂₄` at `i∞` [Lee, proof of Cor. 6.2].
example : Tendsto (fun z => F₂₄ z / cexp (2 * π * I * z) ^ 3) atImInfty (𝓝 3657830400) :=
  tendsto_F₂₄_div

-- `L₁,₀` is eventually positive on the imaginary axis.
example : ResToImagAxis.EventuallyPos L₁₀₂₄ := L₁₀₂₄_eventuallyPos

-- The coefficients `n σₖ(n)` are polynomially bounded.
example (k : ℕ) : IsPolyBounded (nSigmaCoeff k) := isPolyBounded_nSigmaCoeff k

-- `F₂₄ = O(q³)` uniformly on the cusp region, and the nomes satisfy `q = r²`.
example : ApproxOn cuspRegion nomeQ F₂₄ 0 3 := approxOn_F₂₄

example (z : ℍ) : nomeQ z = nomeR z ^ 2 := nomeQ_eq_nomeR_sq z

-- A function with positive derivative `D F` on the imaginary axis, real there and tending to `0`,
-- is positive there [Lee, Prop. 3.2].
example {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (hreal : ResToImagAxis.Real F)
    (hlim : Tendsto F.resToImagAxis atTop (𝓝 0)) (hD : ResToImagAxis.Pos (D F)) :
    ResToImagAxis.Pos F :=
  resToImagAxis_pos_of_D_pos hF hreal hlim hD

-- The local anti-Serre lemma on `(a, b]`.
example {f f' d e : ℝ → ℝ} {a b k : ℝ} (hd : ∀ x ∈ Set.Ioc a b, 0 < d x)
    (hdd : ∀ x ∈ Set.Ioc a b, HasDerivAt d (-2 * π * (e x * d x)) x)
    (hfd : ∀ x ∈ Set.Ioc a b, HasDerivAt f (f' x) x)
    (hserre : ∀ x ∈ Set.Ioo a b, 0 < -(2 * π)⁻¹ * f' x - k / 12 * e x * f x)
    (hb : 0 < f b) : ∀ x ∈ Set.Ioc a b, 0 < f x :=
  MathlibExt.SerreDerivative.pos_of_serre_pos_Ioc hd hdd hfd hserre hb

-- [Lee, (60)], [CKMRV, (4.4)].
example {t : ℝ} (ht : 0 < t) : F₂₄Real t - 432 * π ^ (-2 : ℤ) * G₂₄Real t < 0 :=
  FG₂₄_inequality_2 ht

-- [Lee, (61)], [CKMRV, (4.5), Lemma A.3].
example {t : ℝ} (ht : 1 ≤ t) :
    725760 / π * Real.exp (2 * π * t) * (t - 10 / (3 * π)) <
      t ^ 10 * (-(F₂₄Real (1 / t)) + 432 * π ^ (-2 : ℤ) * G₂₄Real (1 / t)) /
        MathlibExt.Discriminant.ΔReal (1 / t) ^ 2 :=
  B₂₄_gt_main ht
