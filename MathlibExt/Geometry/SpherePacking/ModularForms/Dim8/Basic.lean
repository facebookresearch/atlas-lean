/-
Copyright (c) the Sphere-Packing-Lean contributors. The source file carries no
copyright line of its own; the project is licensed under the Apache License,
Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/ModularForms/FG/Basic.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved into the namespace
`MathlibExt.Geometry.SpherePacking.Dim8`; adapted the proofs to the current Mathlib API and
replaced helpers by Mathlib or ATLAS declarations;
then renamed, privatized and deduplicated declarations and cited the published sources by
statement number.
-/

module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.NumberTheory.ModularForms.SlashActions
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

public import MathlibExt.NumberTheory.ModularForms.SerreDerivative.Basic
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import MathlibExt.NumberTheory.ModularForms.SerreDerivative.AntiSerreDerPos
public import MathlibExt.NumberTheory.ModularForms.Quasimodular.E2E4E6
public import MathlibExt.NumberTheory.ModularForms.ThetaConstants.QExpansion
public import MathlibExt.NumberTheory.ModularForms.ThetaConstants.Basic
public import MathlibExt.NumberTheory.ModularForms.ThetaConstants.Positivity
public import MathlibExt.NumberTheory.ModularForms.ThetaConstants.SlashActions
public import MathlibExt.NumberTheory.ModularForms.ThetaConstants.JacobiIdentity
public import MathlibExt.NumberTheory.ModularForms.ThetaConstants.LevelOneTwoIdentities
public import MathlibExt.NumberTheory.ModularForms.ThetaConstants.SerreDerivative
import MathlibExt.Tactic.FunPropExt

/-!
# The modular forms `F` and `G`

This file defines the key modular forms `F` and `G` (and related auxiliary functions) used in the
eight-dimensional magic-function development, together with basic facts and the modular linear
differential equations they satisfy.

## Main declarations
* `F`, `G`: [Lee, (50), (51)]
* `L₁₀`: [Lee, (55)]
* `FReal`, `GReal`, `FmodGReal`
* `serreDerivative_serreDerivative_F`, `serreDerivative_serreDerivative_G`: [Lee, (56), (57)]

## References

* [Lee] S. Lee, *Algebraic proof of modular form inequalities for optimal sphere packings*,
  arXiv:2406.14659v3, Section 5; equations are numbered as in v3.
-/

open scoped Real Manifold Topology ArithmeticFunction.sigma ModularForm MatrixGroups Derivative
open Filter Complex UpperHalfPlane
open ModularForm
open MathlibExt.ThetaConstants MathlibExt.Discriminant MathlibExt.Quasimodular
  MathlibExt.SerreDerivative MathlibExt.ImaginaryAxis MathlibExt.QSeries
  MathlibExt.SlashGenerators

namespace MathlibExt.Geometry.SpherePacking.Dim8
open scoped MathlibExt.FunPropExt
open Derivative
open EisensteinSeries

/-- The function $F = (E_2 E_4 - E_6)^2$ on $\mathbb{H}$ [Lee, (50)], where $E_2$, $E_4$, $E_6$
are the Eisenstein series normalized to constant term $1$. -/
@[expose] public noncomputable def F := (E2 * E₄.toFun - E₆.toFun) ^ 2

/-- The function $G = H_2^3\,(2H_2^2 + 5H_2H_4 + 5H_4^2)$ on $\mathbb{H}$ [Lee, (51)], where
$H_2 = \Theta_2^4$ and $H_4 = \Theta_4^4$. -/
@[expose] public noncomputable def G := H₂ ^ 3 * (2 * H₂ ^ 2 + 5 * H₂ * H₄ + 5 * H₄ ^ 2)

/-- The function $-DE_2$ on $\mathbb{H}$, where $D = \frac{1}{2\pi i}\frac{d}{dz}$. -/
@[expose] public noncomputable def negDE₂ := - (D E2)


/-- The function $L_{10} = (DF)\,G - F\,(DG)$ on $\mathbb{H}$ [Lee, (55)], where
$D = \frac{1}{2\pi i}\frac{d}{dz}$. -/
@[expose] public noncomputable def L₁₀ := (D F) * G - F * (D G)

/-- The real function $t \mapsto \operatorname{Re} F(it)$ for $t > 0$, extended by $0$ to
$t \le 0$. -/
@[expose] public noncomputable def FReal (t : ℝ) : ℝ := (F.resToImagAxis t).re

/-- The real function $t \mapsto \operatorname{Re} G(it)$ for $t > 0$, extended by $0$ to
$t \le 0$. -/
@[expose] public noncomputable def GReal (t : ℝ) : ℝ := (G.resToImagAxis t).re

/-- The real function $t \mapsto$ `FReal` $t$ / `GReal` $t$: it is
$\operatorname{Re} F(it) / \operatorname{Re} G(it)$ for $t > 0$ and $0$ for $t \le 0$, with Lean's
convention $x / 0 = 0$. -/
@[expose] public noncomputable def FmodGReal (t : ℝ) : ℝ := (FReal t) / (GReal t)

private theorem resToImagAxis_eq_of_real (F : ℍ → ℂ) (hF : ResToImagAxis.Real F) {t : ℝ}
    (ht : 0 < t) : F.resToImagAxis t = ((F.resToImagAxis t).re : ℂ) := by
  have him : (F.resToImagAxis t).im = 0 := by
    simpa [] using hF t ht
  apply Complex.ext <;> simp [him]


/-- For $t > 0$, $F(it)$ is real and equals `FReal` $t = \operatorname{Re} F(it)$. -/
public theorem F_eq_FReal {t : ℝ} (ht : 0 < t) : F.resToImagAxis t = FReal t := by
  have hbase : ResToImagAxis.Real (E2 * E₄.toFun - E₆.toFun) :=
    .sub (.mul E₂_imag_axis_real E₄_imag_axis_real) E₆_imag_axis_real
  have hF : ResToImagAxis.Real F := by simpa [F, pow_two] using hbase.mul hbase
  simpa [FReal] using resToImagAxis_eq_of_real (F := F) hF ht

/-- For $t > 0$, $G(it)$ is real and equals `GReal` $t = \operatorname{Re} G(it)$. -/
public theorem G_eq_GReal {t : ℝ} (ht : 0 < t) : G.resToImagAxis t = GReal t := by
  have hconst (c : ℝ) : ResToImagAxis.Real (fun _ : ℍ => (c : ℂ)) := by
    intro u hu; simp [Function.resToImagAxis, hu]
  have hH2_sq : ResToImagAxis.Real (H₂ ^ 2) := by
    simpa [pow_two] using H₂_imag_axis_real.mul H₂_imag_axis_real
  have hH2_cube : ResToImagAxis.Real (H₂ ^ 3) := by
    simpa [pow_succ, pow_two, Nat.succ_eq_add_one, mul_assoc] using
      hH2_sq.mul H₂_imag_axis_real
  have hH4_sq : ResToImagAxis.Real (H₄ ^ 2) := by
    simpa [pow_two] using H₄_imag_axis_real.mul H₄_imag_axis_real
  have hpoly : ResToImagAxis.Real (2 * H₂ ^ 2 + 5 * H₂ * H₄ + 5 * H₄ ^ 2) := by
    refine .add (.add ?_ ?_) ?_
    · exact (hconst 2).mul hH2_sq
    · have h5 : ResToImagAxis.Real (5 : ℍ → ℂ) := by
        intro u hu; simp [Function.resToImagAxis, hu]
      simpa [mul_assoc] using h5.mul (H₂_imag_axis_real.mul H₄_imag_axis_real)
    · exact (hconst 5).mul hH4_sq
  have hG : ResToImagAxis.Real G := by
    simpa [G, mul_assoc] using hH2_cube.mul hpoly
  simpa [GReal] using resToImagAxis_eq_of_real (F := G) hG ht

/-- For $t > 0$, `FmodGReal` $t = F(it) / G(it)$ as complex numbers (with Lean's convention
$x / 0 = 0$). -/
public theorem FmodG_eq_FmodGReal {t : ℝ} (ht : 0 < t) :
    FmodGReal t = (F.resToImagAxis t) / (G.resToImagAxis t) := by
  have hF := F_eq_FReal (t := t) ht
  have hG := G_eq_GReal (t := t) ht
  change (FmodGReal t : ℂ) = (F.resToImagAxis t) / (G.resToImagAxis t)
  rw [hF, hG]
  simp [FmodGReal, FReal, GReal, Complex.ofReal_div]

/-- $F$ is holomorphic on $\mathbb{H}$. -/
@[fun_prop] public theorem F_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F := by
  have h : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (E2 * E₄.toFun - E₆.toFun) :=
    MDifferentiable.sub (MDifferentiable.mul E2_mdifferentiable E₄.holo') E₆.holo'
  simpa [F, pow_two] using MDifferentiable.mul h h

/-- $G$ is holomorphic on $\mathbb{H}$. -/
@[fun_prop] public theorem G_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G := by
  have : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H₂ := H₂_SIF_MDifferentiable
  have : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H₄ := H₄_SIF_MDifferentiable
  unfold G; fun_prop

/-- $L_{10} = (DF)\,G - F\,(DG)$ is holomorphic on $\mathbb{H}$. -/
@[fun_prop] public theorem L₁₀_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) L₁₀ := by
  simpa [L₁₀] using
    (MDifferentiable.mul (normalizedDerivOfComplex_mdifferentiable F_holo) G_holo).sub
      (MDifferentiable.mul F_holo (normalizedDerivOfComplex_mdifferentiable G_holo))

/-- For $t > 0$, `FReal` ($t \mapsto \operatorname{Re} F(it)$) is differentiable at $t$. -/
public theorem differentiableAt_FReal {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ FReal t := by
  exact Complex.reCLM.differentiableAt.comp t (differentiableAt_resToImagAxis F F_holo t ht)

/-- For $t > 0$, `GReal` ($t \mapsto \operatorname{Re} G(it)$) is differentiable at $t$. -/
public theorem differentiableAt_GReal {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ GReal t := by
  exact Complex.reCLM.differentiableAt.comp t (differentiableAt_resToImagAxis G G_holo t ht)

/-- Mathlib's `ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq`, as an identity of functions. -/
private lemma Δ_eq_E₄_E₆ : (Δ : ℍ → ℂ) = 1728⁻¹ * (E₄.toFun ^ 3 - E₆.toFun ^ 2) := by
  ext z
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.inv_apply, Pi.ofNat_apply]
  rw [show Δ z = _ from ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z]
  change _ = 1728⁻¹ * (E₄ z ^ 3 - E₆ z ^ 2)
  ring

/-- Ramanujan's equation for `E₂` (Mathlib's `normalizedDerivOfComplex_E₂`), in the
product form used below. -/
private lemma D_E2_eq : D E2 = 12⁻¹ * (E2 * E2 - E₄.toFun) := by
  rw [normalizedDerivOfComplex_E₂]; ext z; simp [sq]

/-- Ramanujan's equation for `E₄` (Mathlib's `normalizedDerivOfComplex_E₄`), in the
product form used below. -/
private lemma D_E4_eq : D (E₄ : ℍ → ℂ) = 3⁻¹ * (E2 * (E₄ : ℍ → ℂ) - (E₆ : ℍ → ℂ)) := by
  rw [normalizedDerivOfComplex_E₄]; ext z; simp

/-- Ramanujan's equation for `E₆` (Mathlib's `normalizedDerivOfComplex_E₆`), in the
product form used below. -/
private lemma D_E6_eq :
    D (E₆ : ℍ → ℂ) = 2⁻¹ * (E2 * (E₆ : ℍ → ℂ) - (E₄ : ℍ → ℂ) * (E₄ : ℍ → ℂ)) := by
  rw [normalizedDerivOfComplex_E₆]; ext z; simp [sq]

lemma serre_D_E₂_mul_E₄_sub_E₆ :
    serreDerivative 5 (E2 * E₄.toFun - E₆.toFun) =
      ((-5 : ℂ) * 12⁻¹) • (E2 * E₆.toFun - E₄.toFun * E₄.toFun) := by
  ext z
  have hDE₄ : D (E₄ : ℍ → ℂ) = 3⁻¹ * (E2 * (E₄ : ℍ → ℂ) - (E₆ : ℍ → ℂ)) := by
    exact D_E4_eq
  have hDE₆ : D (E₆ : ℍ → ℂ) = 2⁻¹ * (E2 * (E₆ : ℍ → ℂ) - (E₄ : ℍ → ℂ) * (E₄ : ℍ → ℂ)) := by
    exact D_E6_eq
  have hDsub :
      D (E2 * (E₄ : ℍ → ℂ) - (E₆ : ℍ → ℂ)) z =
        D (E2 * (E₄ : ℍ → ℂ)) z - D (E₆ : ℍ → ℂ) z := by
    simpa [Pi.sub_apply] using congrArg (fun f : ℍ → ℂ => f z)
      (normalizedDerivOfComplex_sub (E2 * (E₄ : ℍ → ℂ)) (E₆
          : ℍ → ℂ) (MDifferentiable.mul E2_mdifferentiable E₄.holo') E₆.holo')
  have hDmul :
      D (E2 * (E₄ : ℍ → ℂ)) z =
        (D E2 * (E₄ : ℍ → ℂ) + E2 * D (E₄ : ℍ → ℂ)) z := by
    simpa using congrArg (fun f : ℍ → ℂ => f z) (normalizedDerivOfComplex_mul E2 (E₄
        : ℍ → ℂ) E2_mdifferentiable E₄.holo')
  simp [serreDerivative_apply, hDsub, hDmul, hDE₄, hDE₆, D_E2_eq, smul_eq_mul, mul_assoc,
    mul_left_comm, mul_comm]
  ring_nf

lemma serre_D_E₂_mul_E₆_sub_E₄_sq :
    serreDerivative 7 (E2 * E₆.toFun - E₄.toFun * E₄.toFun) =
      ((-7 : ℂ) * 12⁻¹) • (E₄.toFun * (E2 * E₄.toFun - E₆.toFun)) := by
  ext z
  have hDE₄ : D (E₄ : ℍ → ℂ) = 3⁻¹ * (E2 * (E₄ : ℍ → ℂ) - (E₆ : ℍ → ℂ)) := by
    exact D_E4_eq
  have hDE₆ : D (E₆ : ℍ → ℂ) = 2⁻¹ * (E2 * (E₆ : ℍ → ℂ) - (E₄ : ℍ → ℂ) * (E₄ : ℍ → ℂ)) := by
    exact D_E6_eq
  have hDsub :
      D (E2 * (E₆ : ℍ → ℂ) - (E₄ : ℍ → ℂ) * (E₄ : ℍ → ℂ)) z =
        D (E2 * (E₆ : ℍ → ℂ)) z - D ((E₄ : ℍ → ℂ) * (E₄ : ℍ → ℂ)) z := by
    simpa [Pi.sub_apply] using congrArg (fun f : ℍ → ℂ => f z)
      (normalizedDerivOfComplex_sub (E2 * (E₆ : ℍ → ℂ)) ((E₄ : ℍ → ℂ) * (E₄ : ℍ → ℂ))
        (MDifferentiable.mul E2_mdifferentiable E₆.holo') (MDifferentiable.mul E₄.holo' E₄.holo'))
  have hDmul₁ :
      D (E2 * (E₆ : ℍ → ℂ)) z =
        (D E2 * (E₆ : ℍ → ℂ) + E2 * D (E₆ : ℍ → ℂ)) z := by
    simpa using congrArg (fun f : ℍ → ℂ => f z) (normalizedDerivOfComplex_mul E2 (E₆
        : ℍ → ℂ) E2_mdifferentiable E₆.holo')
  have hDmul₂ :
      D ((E₄ : ℍ → ℂ) * (E₄ : ℍ → ℂ)) z =
        (D (E₄ : ℍ → ℂ) * (E₄ : ℍ → ℂ) + (E₄ : ℍ → ℂ) * D (E₄ : ℍ → ℂ)) z := by
    simpa using congrArg (fun f : ℍ → ℂ => f z)
      (normalizedDerivOfComplex_mul (E₄ : ℍ → ℂ) (E₄ : ℍ → ℂ) E₄.holo' E₄.holo')
  simp [serreDerivative_apply, hDsub, hDmul₁, hDmul₂, hDE₄, hDE₆, D_E2_eq, smul_eq_mul, mul_assoc,
    mul_left_comm, mul_comm]
  ring_nf

/-- `∂₁₀ F = (-5/6) • ((E₂E₄ - E₆) * (E₂E₆ - E₄²))`. -/
private lemma serre_D_ten_F :
    serreDerivative 10 F = ((-5 : ℂ) * 6⁻¹) •
      ((E2 * E₄.toFun - E₆.toFun) * (E2 * E₆.toFun - E₄.toFun * E₄.toFun)) := by
  set A := E2 * E₄.toFun - E₆.toFun with hA
  set B := E2 * E₆.toFun - E₄.toFun * E₄.toFun
  have hA_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) A :=
    (MDifferentiable.mul E2_mdifferentiable E₄.holo').sub E₆.holo'
  have hS5 : serreDerivative 5 A = ((-5 : ℂ) * 12⁻¹) • B := serre_D_E₂_mul_E₄_sub_E₆
  have hmul : serreDerivative 10 (A * A) = (serreDerivative 5 A) * A + A * (serreDerivative 5 A)
      := by
    simpa [show (5 : ℂ) + 5 = 10 by norm_num] using
      (serreDerivative_mul 5 5 hA_holo hA_holo)
  rw [show F = A ^ 2 by simp [F, hA], pow_two, hmul]
  simp only [hS5, neg_mul, _root_.neg_smul]
  ext z; simp [smul_eq_mul]; ring_nf

/-- The modular linear differential equation satisfied by $F$ [Lee, (56)]:

$$\partial_{12}\partial_{10} F = \tfrac56 E_4 F + 7200\,\Delta\,(-DE_2),$$

where $\partial_k \varphi = D\varphi - \tfrac{k}{12} E_2 \varphi$ is the weight-$k$ Serre
derivative, $D = \frac{1}{2\pi i}\frac{d}{dz}$ and $\Delta$ is the modular discriminant. -/
public theorem serreDerivative_serreDerivative_F :
    serreDerivative 12 (serreDerivative 10 F) = 5 * 6⁻¹ * E₄.toFun * F + 7200 * Δ * negDE₂ := by
  set A := E2 * E₄.toFun - E₆.toFun with hA
  set B := E2 * E₆.toFun - E₄.toFun * E₄.toFun with hB
  have hA_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) A :=
    (MDifferentiable.mul E2_mdifferentiable E₄.holo').sub E₆.holo'
  have hB_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) B :=
    (MDifferentiable.mul E2_mdifferentiable E₆.holo').sub (MDifferentiable.mul E₄.holo' E₄.holo')
  have hS5 : serreDerivative 5 A = ((-5 : ℂ) * 12⁻¹) • B := serre_D_E₂_mul_E₄_sub_E₆
  have hS7 : serreDerivative 7 B = ((-7 : ℂ) * 12⁻¹) • (E₄.toFun * A) := by
    simpa [hA, hB, mul_assoc] using serre_D_E₂_mul_E₆_sub_E₄_sq
  have hAB : serreDerivative 12 (A * B) = (serreDerivative 5 A) * B + A * (serreDerivative 7 B)
      := by
    simpa [show (5 : ℂ) + 7 = 12 by norm_num] using
      (serreDerivative_mul 5 7 hA_holo hB_holo)
  have hnegDE₂' : negDE₂ = 12⁻¹ * (E₄.toFun - E2 * E2) := by
    ext w; simp [negDE₂, D_E2_eq, sub_eq_add_neg]; ring_nf
  rw [serre_D_ten_F, serreDerivative_smul (12 : ℂ) ((-5 : ℂ) * 6⁻¹) (F
      := (A * B)) (hA_holo.mul hB_holo), hAB, hS5, hS7]
  ext z
  simp [show F = A ^ 2 by simp [F, hA], hA, hB, Δ_eq_E₄_E₆, hnegDE₂', smul_eq_mul]
  ring_nf

/-- Serre derivative of `H₂^2` (a step toward `serreDerivative_serreDerivative_G`). -/
private lemma serre_D_four_H₂_sq :
    serreDerivative 4 (H₂ ^ 2) = (1 / 3 : ℂ) • (H₂ ^ 3) + (2 / 3 : ℂ) • (H₂ ^ 2 * H₄) := by
  have hH2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H₂ := H₂_SIF_MDifferentiable
  have hmul' : serreDerivative 4 (H₂ ^ 2) = (serreDerivative 2 H₂) * H₂ + H₂ * (serreDerivative 2
      H₂) := by
    simpa [pow_two, show (2 : ℂ) + 2 = 4 by norm_num] using
      (serreDerivative_mul 2 2 hH2 hH2)
  rw [hmul', serreDerivative_H₂]
  ext z
  simp [smul_eq_mul, pow_succ, mul_assoc, mul_comm, Pi.mul_apply, Pi.add_apply]
  ring_nf

/-- Serre derivative of `H₂^3` (a step toward `serreDerivative_serreDerivative_G`). -/
private lemma serre_D_six_H₂_cube :
    serreDerivative 6 (H₂ ^ 3) = (1 / 2 : ℂ) • (H₂ ^ 4) + H₂ ^ 3 * H₄ := by
  have hH2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H₂ := H₂_SIF_MDifferentiable
  have hH2_sq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (H₂ ^ 2) := hH2.pow 2
  have hmul' : serreDerivative 6 (H₂ ^ 3) = (serreDerivative 4 (H₂ ^ 2)) * H₂ + (H₂ ^ 2) *
      (serreDerivative 2 H₂) := by
    simpa [pow_succ, pow_two, Nat.succ_eq_add_one, mul_assoc,
      show (4 : ℂ) + 2 = 6 by norm_num] using
      (serreDerivative_mul 4 2 hH2_sq hH2)
  rw [hmul', serre_D_four_H₂_sq, serreDerivative_H₂]
  ext z
  simp [smul_eq_mul, pow_succ, mul_assoc, mul_comm, Pi.mul_apply, Pi.add_apply]
  ring_nf

/-- Serre derivative of `H₂^4` (a step toward `serreDerivative_serreDerivative_G`). -/
private lemma serre_D_eight_H₂_pow4 :
    serreDerivative 8 (H₂ ^ 4) = (2 / 3 : ℂ) • (H₂ ^ 5) + (4 / 3 : ℂ) • (H₂ ^ 4 * H₄) := by
  have hH2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H₂ := H₂_SIF_MDifferentiable
  have hH2_cube : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (H₂ ^ 3) := hH2.pow 3
  have hmul' : serreDerivative 8 (H₂ ^ 4) = (serreDerivative 6 (H₂ ^ 3)) * H₂ + (H₂ ^ 3) *
      (serreDerivative 2 H₂) := by
    simpa [pow_succ, pow_two, Nat.succ_eq_add_one, mul_assoc,
      show (6 : ℂ) + 2 = 8 by norm_num] using
      (serreDerivative_mul 6 2 hH2_cube hH2)
  rw [hmul', serre_D_six_H₂_cube, serreDerivative_H₂]
  ext z
  simp [smul_eq_mul, pow_succ, mul_assoc, mul_comm, Pi.mul_apply, Pi.add_apply]
  ring_nf

/-- Serre derivative of `H₂^5` (a step toward `serreDerivative_serreDerivative_G`). -/
private lemma serre_D_ten_H₂_pow5 :
    serreDerivative 10 (H₂ ^ 5) = (5 / 6 : ℂ) • (H₂ ^ 6) + (5 / 3 : ℂ) • (H₂ ^ 5 * H₄) := by
  have hH2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H₂ := H₂_SIF_MDifferentiable
  have hH2_pow4 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (H₂ ^ 4) := hH2.pow 4
  have hmul' : serreDerivative 10 (H₂ ^ 5) = (serreDerivative 8 (H₂ ^ 4)) * H₂ + (H₂ ^ 4) *
      (serreDerivative 2 H₂) := by
    simpa [pow_succ, pow_two, Nat.succ_eq_add_one, mul_assoc,
      show (8 : ℂ) + 2 = 10 by norm_num] using
      (serreDerivative_mul 8 2 hH2_pow4 hH2)
  rw [hmul', serre_D_eight_H₂_pow4, serreDerivative_H₂]
  ext z
  simp [smul_eq_mul, pow_succ, mul_assoc, mul_comm, Pi.mul_apply, Pi.add_apply]
  ring_nf

/-- Serre derivative of `H₄^2` (a step toward `serreDerivative_serreDerivative_G`). -/
private lemma serre_D_four_H₄_sq :
    serreDerivative 4 (H₄ ^ 2) = (-2 / 3 : ℂ) • (H₂ * H₄ ^ 2) + (-1 / 3 : ℂ) • (H₄ ^ 3) := by
  have hH4 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H₄ := H₄_SIF_MDifferentiable
  have hmul' : serreDerivative 4 (H₄ ^ 2) = (serreDerivative 2 H₄) * H₄ + H₄ * (serreDerivative 2
      H₄) := by
    simpa [pow_two, show (2 : ℂ) + 2 = 4 by norm_num] using
      (serreDerivative_mul 2 2 hH4 hH4)
  rw [hmul', serreDerivative_H₄]
  ext z
  simp [smul_eq_mul, pow_succ, mul_comm, Pi.mul_apply, Pi.add_apply]
  ring_nf

/-- Serre derivative of `H₄^3` (a step toward `serreDerivative_serreDerivative_G`). -/
private lemma serre_D_six_H₄_cube :
    serreDerivative 6 (H₄ ^ 3) = (-1 : ℂ) • (H₂ * H₄ ^ 3) + (-1 / 2 : ℂ) • (H₄ ^ 4) := by
  have hH4 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H₄ := H₄_SIF_MDifferentiable
  have hH4_sq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (H₄ ^ 2) := hH4.pow 2
  have hmul' : serreDerivative 6 (H₄ ^ 3) = (serreDerivative 4 (H₄ ^ 2)) * H₄ + (H₄ ^ 2) *
      (serreDerivative 2 H₄) := by
    simpa [pow_succ, pow_two, Nat.succ_eq_add_one, mul_assoc,
      show (4 : ℂ) + 2 = 6 by norm_num] using
      (serreDerivative_mul 4 2 hH4_sq hH4)
  rw [hmul', serre_D_four_H₄_sq, serreDerivative_H₄]
  ext z
  simp [smul_eq_mul, pow_succ, mul_assoc, mul_comm, Pi.mul_apply, Pi.add_apply]
  ring_nf

/-- Serre derivative of `H₂ * H₄` (a step toward `serreDerivative_serreDerivative_G`). -/
private lemma serre_D_four_H₂_mul_H₄ :
    serreDerivative 4 (H₂ * H₄) = (1 / 6 : ℂ) • (H₂ * H₄ ^ 2 - H₂ ^ 2 * H₄) := by
  have hH2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H₂ := H₂_SIF_MDifferentiable
  have hH4 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H₄ := H₄_SIF_MDifferentiable
  have hmul' : serreDerivative 4 (H₂ * H₄) = (serreDerivative 2 H₂) * H₄ + H₂ * (serreDerivative 2
      H₄) := by
    simpa [show (2 : ℂ) + 2 = 4 by norm_num] using
      (serreDerivative_mul 2 2 hH2 hH4)
  rw [hmul', serreDerivative_H₂, serreDerivative_H₄]
  ext z
  simp [smul_eq_mul, pow_two, mul_left_comm, mul_comm, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
  ring_nf

/-- Serre derivative of the polynomial part of `G`, i.e. `2*H₂^2 + 5*H₂*H₄ + 5*H₄^2`. -/
private lemma serre_D_four_G_poly :
    serreDerivative 4 (2 * H₂ ^ 2 + 5 * H₂ * H₄ + 5 * H₄ ^ 2 : UpperHalfPlane → ℂ) =
      (2 / 3 : ℂ) • (H₂ ^ 3) + (1 / 2 : ℂ) • (H₂ ^ 2 * H₄) +
        (-5 / 2 : ℂ) • (H₂ * H₄ ^ 2) + (-5 / 3 : ℂ) • (H₄ ^ 3) := by
  have hH2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H₂ := H₂_SIF_MDifferentiable
  have hH4 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H₄ := H₄_SIF_MDifferentiable
  set T1 : UpperHalfPlane → ℂ := (2 : ℂ) • (H₂ ^ 2)
  set T2 : UpperHalfPlane → ℂ := (5 : ℂ) • (H₂ * H₄)
  set T3 : UpperHalfPlane → ℂ := (5 : ℂ) • (H₄ ^ 2)
  have hT1 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T1 := (hH2.pow 2).const_smul _
  have hT2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T2 := (hH2.mul hH4).const_smul _
  have hT3 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T3 := (hH4.pow 2).const_smul _
  have hT12 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (T1 + T2) := hT1.add hT2
  have hP_eq :
      (2 * H₂ ^ 2 + 5 * H₂ * H₄ + 5 * H₄ ^ 2 : UpperHalfPlane → ℂ) = T1 + T2 + T3 := by
    ext z
    simp [T1, T2, T3, smul_eq_mul, Pi.add_apply, Pi.mul_apply, mul_assoc, add_assoc]
  rw [hP_eq]
  rw [serreDerivative_add (4 : ℂ) (F := (T1 + T2)) (G := T3) hT12 hT3]
  rw [serreDerivative_add (4 : ℂ) (F := T1) (G := T2) hT1 hT2]
  simp only [one_div]
  rw [serreDerivative_smul (4 : ℂ) (2 : ℂ) (F := (H₂ ^ 2)) (hH2.pow 2)]
  rw [serreDerivative_smul (4 : ℂ) (5 : ℂ) (F := (H₂ * H₄)) (hH2.mul hH4)]
  rw [serreDerivative_smul (4 : ℂ) (5 : ℂ) (F := (H₄ ^ 2)) (hH4.pow 2)]
  rw [serre_D_four_H₂_sq, serre_D_four_H₂_mul_H₄, serre_D_four_H₄_sq]
  ext z
  simp [smul_eq_mul, pow_succ, mul_assoc, mul_comm, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
  ring_nf

/-- Explicit expansion of `∂₁₀ G` as a sum of monomials in `H₂` and `H₄`. -/
private lemma serre_D_ten_G :
    serreDerivative 10 G =
      (5 / 3 : ℂ) • (H₂ ^ 6) + (5 : ℂ) • (H₂ ^ 5 * H₄) + (5 : ℂ) • (H₂ ^ 4 * H₄ ^ 2) +
        (10 / 3 : ℂ) • (H₂ ^ 3 * H₄ ^ 3) := by
  have hH2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H₂ := H₂_SIF_MDifferentiable
  have hH4 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H₄ := H₄_SIF_MDifferentiable
  have hH2_cube : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (H₂ ^ 3) := hH2.pow 3
  set hP : UpperHalfPlane → ℂ := 2 * H₂ ^ 2 + 5 * H₂ * H₄ + 5 * H₄ ^ 2 with hP_def
  have hP_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) hP := by
    simpa [hP_def] using (by
      fun_prop : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (2 * H₂ ^ 2 + 5 * H₂ * H₄ + 5 * H₄ ^ 2))
  have hmul' :
      serreDerivative 10 G = (serreDerivative 6 (H₂ ^ 3)) * hP + (H₂ ^ 3) * (serreDerivative 4 hP)
          := by
    simpa [G, hP_def, mul_assoc, show (6 : ℂ) + 4 = 10 by norm_num] using
      (serreDerivative_mul 6 4 hH2_cube hP_holo)
  rw [hmul', serre_D_six_H₂_cube, show hP = _ from hP_def, serre_D_four_G_poly]
  ext z
  simp [smul_eq_mul, pow_succ, mul_assoc, mul_comm, Pi.mul_apply, Pi.add_apply]
  ring_nf

/-- Serre derivative of `H₂^6` (a step toward `serreDerivative_serreDerivative_G`). -/
private lemma serre_D_twelve_H₂_pow6 :
    serreDerivative 12 (H₂ ^ 6) = (H₂ ^ 7) + (2 : ℂ) • (H₂ ^ 6 * H₄) := by
  have hH2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H₂ := H₂_SIF_MDifferentiable
  have hH2_pow5 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (H₂ ^ 5) := hH2.pow 5
  have hmul' :
      serreDerivative 12 (H₂ ^ 6) = (serreDerivative 10 (H₂ ^ 5)) * H₂ + (H₂ ^ 5) * (serreDerivative
          2 H₂) := by
    simpa [pow_succ, pow_two, Nat.succ_eq_add_one, mul_assoc,
      show (10 : ℂ) + 2 = 12 by norm_num] using
      (serreDerivative_mul 10 2 hH2_pow5 hH2)
  rw [hmul', serre_D_ten_H₂_pow5, serreDerivative_H₂]
  ext z
  simp [smul_eq_mul, pow_succ, mul_assoc, mul_comm, Pi.mul_apply, Pi.add_apply]
  ring_nf

/-- Serre derivative of `H₂^5 * H₄` (a step toward `serreDerivative_serreDerivative_G`). -/
private lemma serre_D_twelve_H₂pow5_mul_H₄ :
    serreDerivative 12 (H₂ ^ 5 * H₄) = (1 / 2 : ℂ) • (H₂ ^ 6 * H₄) + (3 / 2 : ℂ) • (H₂ ^ 5 * H₄ ^ 2)
        := by
  have hH2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H₂ := H₂_SIF_MDifferentiable
  have hH4 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H₄ := H₄_SIF_MDifferentiable
  have hH2_pow5 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (H₂ ^ 5) := hH2.pow 5
  have hmul' :
      serreDerivative 12 (H₂ ^ 5 * H₄) = (serreDerivative 10 (H₂ ^ 5)) * H₄ + (H₂ ^ 5) *
          (serreDerivative 2 H₄) := by
    simpa [show (10 : ℂ) + 2 = 12 by norm_num] using
      (serreDerivative_mul 10 2 hH2_pow5 hH4)
  rw [hmul', serre_D_ten_H₂_pow5, serreDerivative_H₄]
  ext z
  simp [smul_eq_mul, pow_succ, mul_assoc, mul_comm, Pi.mul_apply, Pi.add_apply]
  ring_nf

/-- Serre derivative of `H₂^4 * H₄^2` (a step toward `serreDerivative_serreDerivative_G`). -/
private lemma serre_D_twelve_H₂pow4_mul_H₄sq :
    serreDerivative 12 (H₂ ^ 4 * H₄ ^ 2) = H₂ ^ 4 * H₄ ^ 3 := by
  have hH2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H₂ := H₂_SIF_MDifferentiable
  have hH4 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H₄ := H₄_SIF_MDifferentiable
  have hH2_pow4 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (H₂ ^ 4) := hH2.pow 4
  have hH4_sq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (H₄ ^ 2) := hH4.pow 2
  have hmul' :
      serreDerivative 12 (H₂ ^ 4 * H₄ ^ 2) =
        (serreDerivative 8 (H₂ ^ 4)) * (H₄ ^ 2) + (H₂ ^ 4) * (serreDerivative 4 (H₄ ^ 2)) := by
    simpa [show (8 : ℂ) + 4 = 12 by norm_num] using
      (serreDerivative_mul 8 4 hH2_pow4 hH4_sq)
  rw [hmul', serre_D_eight_H₂_pow4, serre_D_four_H₄_sq]
  ext z
  simp [smul_eq_mul, pow_succ, mul_assoc, mul_comm, Pi.mul_apply, Pi.add_apply]
  ring_nf

/-- Serre derivative of `H₂^3 * H₄^3` (a step toward `serreDerivative_serreDerivative_G`). -/
private lemma serre_D_twelve_H₂cube_mul_H₄cube :
    serreDerivative 12 (H₂ ^ 3 * H₄ ^ 3) =
      (-1 / 2 : ℂ) • (H₂ ^ 4 * H₄ ^ 3) + (1 / 2 : ℂ) • (H₂ ^ 3 * H₄ ^ 4) := by
  have hH2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H₂ := H₂_SIF_MDifferentiable
  have hH4 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H₄ := H₄_SIF_MDifferentiable
  have hH2_cube : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (H₂ ^ 3) := hH2.pow 3
  have hH4_cube : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (H₄ ^ 3) := hH4.pow 3
  have hmul' :
      serreDerivative 12 (H₂ ^ 3 * H₄ ^ 3) =
        (serreDerivative 6 (H₂ ^ 3)) * (H₄ ^ 3) + (H₂ ^ 3) * (serreDerivative 6 (H₄ ^ 3)) := by
    simpa [show (6 : ℂ) + 6 = 12 by norm_num] using
      (serreDerivative_mul 6 6 hH2_cube hH4_cube)
  rw [hmul', serre_D_six_H₂_cube, serre_D_six_H₄_cube]
  ext z
  simp [smul_eq_mul, pow_succ, mul_assoc, mul_comm, Pi.mul_apply, Pi.add_apply]
  ring_nf

/-- Expand `∂₁₂ (∂₁₀ G)` as a linear combination of monomial Serre derivatives. -/
private lemma serre_D_twelve_serre_D_ten_G_expand :
    serreDerivative 12 (serreDerivative 10 G) =
      (5 / 3 : ℂ) • (serreDerivative 12 (H₂ ^ 6)) +
        (5 : ℂ) • (serreDerivative 12 (H₂ ^ 5 * H₄)) +
        (5 : ℂ) • (serreDerivative 12 (H₂ ^ 4 * H₄ ^ 2)) +
        (10 / 3 : ℂ) • (serreDerivative 12 (H₂ ^ 3 * H₄ ^ 3)) := by
  have hH2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H₂ := H₂_SIF_MDifferentiable
  have hH4 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H₄ := H₄_SIF_MDifferentiable
  have hH2_cube : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (H₂ ^ 3) := hH2.pow 3
  have hH2_pow4 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (H₂ ^ 4) := hH2.pow 4
  have hH2_pow5 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (H₂ ^ 5) := hH2.pow 5
  have hH2_pow6 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (H₂ ^ 6) := hH2.pow 6
  have hH4_sq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (H₄ ^ 2) := hH4.pow 2
  have hH4_cube : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (H₄ ^ 3) := hH4.pow 3
  set U1 : UpperHalfPlane → ℂ := (5 / 3 : ℂ) • (H₂ ^ 6)
  set U2 : UpperHalfPlane → ℂ := (5 : ℂ) • (H₂ ^ 5 * H₄)
  set U3 : UpperHalfPlane → ℂ := (5 : ℂ) • (H₂ ^ 4 * H₄ ^ 2)
  set U4 : UpperHalfPlane → ℂ := (10 / 3 : ℂ) • (H₂ ^ 3 * H₄ ^ 3)
  have hU1 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) U1 := hH2_pow6.const_smul _
  have hU2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) U2 := (hH2_pow5.mul hH4).const_smul _
  have hU3 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) U3 := (hH2_pow4.mul hH4_sq).const_smul _
  have hU4 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) U4 := (hH2_cube.mul hH4_cube).const_smul _
  have hU12 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (U1 + U2) := hU1.add hU2
  have hU123 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ((U1 + U2) + U3) := hU12.add hU3
  have hS10G' : serreDerivative 10 G = ((U1 + U2) + U3) + U4 := by
    simpa [U1, U2, U3, U4, add_assoc] using serre_D_ten_G
  rw [hS10G']
  rw [serreDerivative_add (12 : ℂ) (F := (U1 + U2) + U3) (G := U4) hU123 hU4]
  rw [serreDerivative_add (12 : ℂ) (F := (U1 + U2)) (G := U3) hU12 hU3]
  rw [serreDerivative_add (12 : ℂ) (F := U1) (G := U2) hU1 hU2]
  rw [serreDerivative_smul (12 : ℂ) (5 / 3 : ℂ) (F := (H₂ ^ 6)) (hH2_pow6)]
  rw [serreDerivative_smul (12 : ℂ) (5 : ℂ) (F := (H₂ ^ 5 * H₄)) (hH2_pow5.mul hH4)]
  rw [serreDerivative_smul (12 : ℂ) (5 : ℂ) (F := (H₂ ^ 4 * H₄ ^ 2)) (hH2_pow4.mul hH4_sq)]
  rw [serreDerivative_smul (12 : ℂ) (10 / 3 : ℂ) (F := (H₂ ^ 3 * H₄ ^ 3)) (hH2_cube.mul hH4_cube)]

/-- The modular linear differential equation satisfied by $G$ [Lee, (57)]:

$$\partial_{12}\partial_{10} G = \tfrac56 E_4 G - 640\,\Delta\,H_2,$$

where $\partial_k \varphi = D\varphi - \tfrac{k}{12} E_2 \varphi$ is the weight-$k$ Serre
derivative, $D = \frac{1}{2\pi i}\frac{d}{dz}$, $\Delta$ is the modular discriminant and
$H_2 = \Theta_2^4$. -/
public theorem serreDerivative_serreDerivative_G :
    serreDerivative 12 (serreDerivative 10 G) = 5 * 6⁻¹ * E₄.toFun * G - 640 * Δ * H₂ := by
  -- The statement is `∂₁₂∂₁₀ G - (5/6)E₄·G = -640·Δ·H₂`.
  -- Distribute `∂₁₂` over the four monomial summands of `∂₁₀ G`, then substitute
  -- the explicit identities. The remaining pointwise identity is polynomial in `H₂` and `H₄`.
  rw [serre_D_twelve_serre_D_ten_G_expand, serre_D_twelve_H₂_pow6, serre_D_twelve_H₂pow5_mul_H₄,
    serre_D_twelve_H₂pow4_mul_H₄sq, serre_D_twelve_H₂cube_mul_H₄cube]
  ext z
  have hE4 := congrArg (fun f => f z) E₄_eq_thetaE4
  have hE6 := congrArg (fun f => f z) E₆_eq_thetaE6
  simp [thetaE4, thetaE6, smul_eq_mul] at hE4 hE6
  simp [G, Δ_eq_E₄_E₆, hE4, hE6, smul_eq_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply] at *
  ring_nf

end MathlibExt.Geometry.SpherePacking.Dim8
