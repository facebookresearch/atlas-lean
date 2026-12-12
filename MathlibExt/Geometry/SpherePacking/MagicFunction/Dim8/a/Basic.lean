/-
Copyright (c) 2025 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/MagicFunction/a/Schwartz/Basic.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved the namespaces `MagicFunction` and
`SpherePacking` into `MathlibExt.Geometry.SpherePacking` and `SpherePacking.ForMathlib` into
`MathlibExt`; split the source file into several files; adapted the proofs
to the current Mathlib API and replaced helpers by Mathlib or ATLAS declarations;
then renamed, privatized and deduplicated declarations and cited the published sources by
statement number.
-/

module

public import MathlibExt.Analysis.Distribution.RadialSchwartzCutoff
public import MathlibExt.NumberTheory.ModularForms.Quasimodular.Eisenstein
public import MathlibExt.Geometry.SpherePacking.MagicFunction.IntegralParametrisations
public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim8.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Measure
public import MathlibExt.NumberTheory.ModularForms.Quasimodular.E2E4E6
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.NumberTheory.ModularForms.Discriminant.Basic
public import MathlibExt.NumberTheory.ModularForms.SerreDerivative.Basic
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import MathlibExt.NumberTheory.ModularForms.SerreDerivative.AntiSerreDerPos
public import MathlibExt.NumberTheory.ModularForms.ThetaConstants.LevelOneTwoIdentities
public import MathlibExt.NumberTheory.ModularForms.Quasimodular.PhiTransformLemmas
public import MathlibExt.NumberTheory.ModularForms.ThetaConstants.QExpansion
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay

/-! # The contour integrals defining the `+1` Fourier eigenfunction `a`

Complex integrands `Φ₁'`, ..., `Φ₆'` built from `φ₀''`, their real parametrisations `Φ₁`, ...,
`Φ₆`, the scalar integrals `I₁'`, ..., `I₆'` and their sum `a'`, the radial functions `I₁`, ...,
`I₆` on `ℝ⁸`, explicit formulas for the integrals, and holomorphy and smoothness of the
integrands.
-/

namespace MathlibExt.Geometry.SpherePacking
open ModularForm (E₄ E₆)
open EisensteinSeries

open MathlibExt.ThetaConstants MathlibExt.Discriminant MathlibExt.Quasimodular
  MathlibExt.SerreDerivative MathlibExt.ImaginaryAxis MathlibExt.QSeries MathlibExt.SlashGenerators
  MathlibExt.Geometry.SpherePacking.Dim8

local notation "V" => EuclideanSpace ℝ (Fin 8)

section a_Basic_section

open scoped UpperHalfPlane
open Set Complex Real MagicFunction.Parametrisations

noncomputable section

variable (r : ℝ)

namespace MagicFunction.a.ComplexIntegrands

/-- For $r \in \mathbb{R}$, the function $\mathbb{C} \to \mathbb{C}$,
$z \mapsto \varphi_0''(-1/(z+1))\,(z+1)^2\,e^{\pi i r z}$, where $\varphi_0''$ is $\varphi_0$
extended by $0$ off $\mathbb{H}$ (`φ₀''`). It is the integrand of `I₁'` and `I₂'`. -/
@[expose] public def Φ₁' : ℂ → ℂ :=
  fun z ↦ φ₀'' (-1 / (z + 1)) * (z + 1) ^ 2 * cexp (π * I * r * (z : ℂ))
/-- For $r \in \mathbb{R}$, `Φ₂' r` is defined to be `Φ₁' r`, the function
$z \mapsto \varphi_0''(-1/(z+1))\,(z+1)^2\,e^{\pi i r z}$, where $\varphi_0''$ is $\varphi_0$
extended by $0$ off $\mathbb{H}$ (`φ₀''`); the copy keeps the indexing of the six contour pieces
uniform. -/
@[expose] public def Φ₂' : ℂ → ℂ := Φ₁' r
/-- For $r \in \mathbb{R}$, the function $\mathbb{C} \to \mathbb{C}$,
$z \mapsto \varphi_0''(-1/(z-1))\,(z-1)^2\,e^{\pi i r z}$, where $\varphi_0''$ is $\varphi_0$
extended by $0$ off $\mathbb{H}$ (`φ₀''`). It is the integrand of `I₃'` and `I₄'`. -/
@[expose] public def Φ₃' : ℂ → ℂ :=
  fun z ↦ φ₀'' (-1 / (z - 1)) * (z - 1) ^ 2 * cexp (π * I * r * (z : ℂ))
/-- For $r \in \mathbb{R}$, `Φ₄' r` is defined to be `Φ₃' r`, the function
$z \mapsto \varphi_0''(-1/(z-1))\,(z-1)^2\,e^{\pi i r z}$, where $\varphi_0''$ is $\varphi_0$
extended by $0$ off $\mathbb{H}$ (`φ₀''`); the copy keeps the indexing of the six contour pieces
uniform. -/
@[expose] public def Φ₄' : ℂ → ℂ := Φ₃' r
/-- For $r \in \mathbb{R}$, the function $\mathbb{C} \to \mathbb{C}$,
$z \mapsto \varphi_0''(-1/z)\,z^2\,e^{\pi i r z}$, where $\varphi_0''$ is $\varphi_0$ extended
by $0$ off $\mathbb{H}$ (`φ₀''`). It is the integrand of `I₅'`. -/
@[expose] public def Φ₅' : ℂ → ℂ :=
  fun z ↦ φ₀'' (-1 / z) * z ^ 2 * cexp (π * I * r * (z : ℂ))
/-- For $r \in \mathbb{R}$, the function $\mathbb{C} \to \mathbb{C}$,
$z \mapsto \varphi_0''(z)\,e^{\pi i r z}$, where $\varphi_0''$ is $\varphi_0$ extended by $0$
off $\mathbb{H}$ (`φ₀''`). It is the integrand of `I₆'`. -/
@[expose] public def Φ₆' : ℂ → ℂ := fun z ↦ φ₀'' z * cexp (π * I * r * (z : ℂ))

end MagicFunction.a.ComplexIntegrands

namespace MagicFunction.a.RealIntegrands

open MagicFunction.a.ComplexIntegrands

/-- For $r \in \mathbb{R}$, the function $\mathbb{R} \to \mathbb{C}$,
$t \mapsto i\,\Phi_1'(r, z_1'(t))$, where $\Phi_1'(r, z)$ is `Φ₁' r z` and $z_1'$ (`z₁'`) is the
contour piece $z_1'(t) = -1 + it$ for $t \in [0, 1]$, extended to be constant outside $[0, 1]$. -/
@[expose] public def Φ₁ : ℝ → ℂ := fun t ↦ I * Φ₁' r (z₁' t)
/-- For $r \in \mathbb{R}$, the function $\mathbb{R} \to \mathbb{C}$,
$t \mapsto \Phi_2'(r, z_2'(t))$, where $\Phi_2'(r, z)$ is `Φ₂' r z` and $z_2'$ (`z₂'`) is the
contour piece $z_2'(t) = -1 + t + i$ for $t \in [0, 1]$, extended to be constant outside
$[0, 1]$. -/
@[expose] public def Φ₂ : ℝ → ℂ := fun t ↦ Φ₂' r (z₂' t)
/-- For $r \in \mathbb{R}$, the function $\mathbb{R} \to \mathbb{C}$,
$t \mapsto i\,\Phi_3'(r, z_3'(t))$, where $\Phi_3'(r, z)$ is `Φ₃' r z` and $z_3'$ (`z₃'`) is the
contour piece $z_3'(t) = 1 + it$ for $t \in [0, 1]$, extended to be constant outside $[0, 1]$. -/
@[expose] public def Φ₃ : ℝ → ℂ := fun t ↦ I * Φ₃' r (z₃' t)
/-- For $r \in \mathbb{R}$, the function $\mathbb{R} \to \mathbb{C}$,
$t \mapsto -\Phi_4'(r, z_4'(t))$, where $\Phi_4'(r, z)$ is `Φ₄' r z` and $z_4'$ (`z₄'`) is the
contour piece $z_4'(t) = 1 - t + i$ for $t \in [0, 1]$, extended to be constant outside
$[0, 1]$. -/
@[expose] public def Φ₄ : ℝ → ℂ := fun t ↦ -1 * Φ₄' r (z₄' t)
/-- For $r \in \mathbb{R}$, the function $\mathbb{R} \to \mathbb{C}$,
$t \mapsto i\,\Phi_5'(r, z_5'(t))$, where $\Phi_5'(r, z)$ is `Φ₅' r z` and $z_5'$ (`z₅'`) is the
contour piece $z_5'(t) = it$ for $t \in [0, 1]$, extended to be constant outside $[0, 1]$. -/
@[expose] public def Φ₅ : ℝ → ℂ := fun t ↦ I * Φ₅' r (z₅' t)
/-- For $r \in \mathbb{R}$, the function $\mathbb{R} \to \mathbb{C}$,
$t \mapsto i\,\Phi_6'(r, z_6'(t))$, where $\Phi_6'(r, z)$ is `Φ₆' r z` and $z_6'$ (`z₆'`) is the
contour piece $z_6'(t) = it$ for $t \ge 1$, extended by the constant $i$ for $t < 1$. -/
@[expose] public def Φ₆ : ℝ → ℂ := fun t ↦ I * Φ₆' r (z₆' t)

/-- For $r \in \mathbb{R}$, `Φ₁ r` is the function $t \mapsto i\,\Phi_1'(r, z_1'(t))$, with
$\Phi_1'(r, z)$ = `Φ₁' r z` and $z_1'$ = `z₁'` (the definition of `Φ₁` unfolded). -/
@[simp] public lemma Φ₁_def : Φ₁ r = fun t ↦ I * Φ₁' r (z₁' t) := rfl
/-- For $r \in \mathbb{R}$, `Φ₂ r` is the function $t \mapsto \Phi_2'(r, z_2'(t))$, with
$\Phi_2'(r, z)$ = `Φ₂' r z` and $z_2'$ = `z₂'` (the definition of `Φ₂` unfolded). -/
@[simp] public lemma Φ₂_def : Φ₂ r = fun t ↦ Φ₂' r (z₂' t) := rfl
/-- For $r \in \mathbb{R}$, `Φ₃ r` is the function $t \mapsto i\,\Phi_3'(r, z_3'(t))$, with
$\Phi_3'(r, z)$ = `Φ₃' r z` and $z_3'$ = `z₃'` (the definition of `Φ₃` unfolded). -/
@[simp] public lemma Φ₃_def : Φ₃ r = fun t ↦ I * Φ₃' r (z₃' t) := rfl
/-- For $r \in \mathbb{R}$, `Φ₄ r` is the function $t \mapsto -\Phi_4'(r, z_4'(t))$, with
$\Phi_4'(r, z)$ = `Φ₄' r z` and $z_4'$ = `z₄'` (the definition of `Φ₄` unfolded). -/
@[simp] public lemma Φ₄_def : Φ₄ r = fun t ↦ -1 * Φ₄' r (z₄' t) := rfl
/-- For $r \in \mathbb{R}$, `Φ₆ r` is the function $t \mapsto i\,\Phi_6'(r, z_6'(t))$, with
$\Phi_6'(r, z)$ = `Φ₆' r z` and $z_6'$ = `z₆'` (the definition of `Φ₆` unfolded). -/
@[simp] public lemma Φ₆_def : Φ₆ r = fun t ↦ I * Φ₆' r (z₆' t) := rfl

end MagicFunction.a.RealIntegrands

namespace MagicFunction.a.RealIntegrals

open MagicFunction.a.RealIntegrands

/-- The function $I_1' : \mathbb{R} \to \mathbb{C}$, $r \mapsto \int_0^1 \Phi_1(r, t)\,dt$ (an
interval integral), where $\Phi_1(r, t)$ is `Φ₁ r t`. -/
@[expose] public def I₁' : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..1, Φ₁ x t
/-- The function $I_2' : \mathbb{R} \to \mathbb{C}$, $r \mapsto \int_0^1 \Phi_2(r, t)\,dt$ (an
interval integral), where $\Phi_2(r, t)$ is `Φ₂ r t`. -/
@[expose] public def I₂' : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..1, Φ₂ x t
/-- The function $I_3' : \mathbb{R} \to \mathbb{C}$, $r \mapsto \int_0^1 \Phi_3(r, t)\,dt$ (an
interval integral), where $\Phi_3(r, t)$ is `Φ₃ r t`. -/
@[expose] public def I₃' : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..1, Φ₃ x t
/-- The function $I_4' : \mathbb{R} \to \mathbb{C}$, $r \mapsto \int_0^1 \Phi_4(r, t)\,dt$ (an
interval integral), where $\Phi_4(r, t)$ is `Φ₄ r t`. -/
@[expose] public def I₄' : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..1, Φ₄ x t
/-- The function $I_5' : \mathbb{R} \to \mathbb{C}$, $r \mapsto -2\int_0^1 \Phi_5(r, t)\,dt$ (an
interval integral), where $\Phi_5(r, t)$ is `Φ₅ r t`. -/
@[expose] public def I₅' : ℝ → ℂ := fun x ↦ -2 * ∫ t in (0 : ℝ)..1, Φ₅ x t
/-- The function $I_6' : \mathbb{R} \to \mathbb{C}$,
$r \mapsto 2\int_{[1, \infty)} \Phi_6(r, t)\,dt$, where $\Phi_6(r, t)$ is `Φ₆ r t`. The integral
is a set integral over $[1, \infty)$, with Lean's convention that it is $0$ when the integrand
is not integrable. -/
@[expose] public def I₆' : ℝ → ℂ := fun x ↦ 2 * ∫ t in Ici (1 : ℝ), Φ₆ x t

/-- The function $a' = I_1' + I_2' + I_3' + I_4' + I_5' + I_6' : \mathbb{R} \to \mathbb{C}$, the sum
of `I₁'`, ..., `I₆'`. -/
@[expose] public def a' : ℝ → ℂ := fun x ↦ I₁' x + I₂' x + I₃' x + I₄' x + I₅' x + I₆' x

end MagicFunction.a.RealIntegrals

open MagicFunction.a.RealIntegrals

namespace MagicFunction.a.RadialFunctions

/-- The function $x \mapsto I_1'(\lVert x\rVert^2)$ on the Euclidean space $\mathbb{R}^8$, with
$I_1'$ = `RealIntegrals.I₁'`. -/
@[expose] public def I₁ : V → ℂ := fun x ↦ I₁' (‖x‖ ^ 2)
/-- The function $x \mapsto I_2'(\lVert x\rVert^2)$ on the Euclidean space $\mathbb{R}^8$, with
$I_2'$ = `RealIntegrals.I₂'`. -/
@[expose] public def I₂ : V → ℂ := fun x ↦ I₂' (‖x‖ ^ 2)
/-- The function $x \mapsto I_3'(\lVert x\rVert^2)$ on the Euclidean space $\mathbb{R}^8$, with
$I_3'$ = `RealIntegrals.I₃'`. -/
@[expose] public def I₃ : V → ℂ := fun x ↦ I₃' (‖x‖ ^ 2)
/-- The function $x \mapsto I_4'(\lVert x\rVert^2)$ on the Euclidean space $\mathbb{R}^8$, with
$I_4'$ = `RealIntegrals.I₄'`. -/
@[expose] public def I₄ : V → ℂ := fun x ↦ I₄' (‖x‖ ^ 2)
/-- The function $x \mapsto I_5'(\lVert x\rVert^2)$ on the Euclidean space $\mathbb{R}^8$, with
$I_5'$ = `RealIntegrals.I₅'`. -/
@[expose] public def I₅ : V → ℂ := fun x ↦ I₅' (‖x‖ ^ 2)
/-- The function $x \mapsto I_6'(\lVert x\rVert^2)$ on the Euclidean space $\mathbb{R}^8$, with
$I_6'$ = `RealIntegrals.I₆'`. -/
@[expose] public def I₆ : V → ℂ := fun x ↦ I₆' (‖x‖ ^ 2)

open intervalIntegral
open MagicFunction.a.ComplexIntegrands MagicFunction.a.RealIntegrands

/-- For $x \in \mathbb{R}^8$, $I_1(x) = I_1'(\lVert x\rVert^2)$, with $I_1$ = `I₁` and $I_1'$ =
`RealIntegrals.I₁'`. -/
@[simp] public lemma I₁_eq (x : V) : I₁ x = I₁' (‖x‖ ^ 2) := rfl
/-- For $x \in \mathbb{R}^8$, $I_2(x) = I_2'(\lVert x\rVert^2)$, with $I_2$ = `I₂` and $I_2'$ =
`RealIntegrals.I₂'`. -/
@[simp] public lemma I₂_eq (x : V) : I₂ x = I₂' (‖x‖ ^ 2) := rfl
/-- For $x \in \mathbb{R}^8$, $I_3(x) = I_3'(\lVert x\rVert^2)$, with $I_3$ = `I₃` and $I_3'$ =
`RealIntegrals.I₃'`. -/
@[simp] public lemma I₃_eq (x : V) : I₃ x = I₃' (‖x‖ ^ 2) := rfl
/-- For $x \in \mathbb{R}^8$, $I_4(x) = I_4'(\lVert x\rVert^2)$, with $I_4$ = `I₄` and $I_4'$ =
`RealIntegrals.I₄'`. -/
@[simp] public lemma I₄_eq (x : V) : I₄ x = I₄' (‖x‖ ^ 2) := rfl
/-- For $x \in \mathbb{R}^8$, $I_5(x) = I_5'(\lVert x\rVert^2)$, with $I_5$ = `I₅` and $I_5'$ =
`RealIntegrals.I₅'`. -/
@[simp] public lemma I₅_eq (x : V) : I₅ x = I₅' (‖x‖ ^ 2) := rfl
/-- For $x \in \mathbb{R}^8$, $I_6(x) = I_6'(\lVert x\rVert^2)$, with $I_6$ = `I₆` and $I_6'$ =
`RealIntegrals.I₆'`. -/
@[simp] public lemma I₆_eq (x : V) : I₆ x = I₆' (‖x‖ ^ 2) := rfl

/-- For $r \in \mathbb{R}$,

$$I_1'(r) =
  \int_0^1 -i\,\varphi_0''(-1/(it))\,t^2\,e^{-\pi i r}\,e^{-\pi r t}\,dt,$$

where $\varphi_0''$ is $\varphi_0$ extended by $0$ off $\mathbb{H}$ (`φ₀''`), and the integral
is an interval integral. -/
public lemma I₁'_eq (r : ℝ) : I₁' r = ∫ t in (0 : ℝ)..1, -I
    * φ₀'' (-1 / (I * t)) * t ^ 2 * cexp (-π * I * r) * cexp (-π * r * t) := by
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [Φ₁, Φ₁', z₁'_eq_of_mem ht, show ((-1 : ℂ) + I * t + 1) = I * t by ring, mul_pow, I_sq,
    show ((π : ℂ) * I * r * (-1 + I * t)) = -π * I * r + -π * r * t by
      linear_combination ↑π * r * t * (I_sq : (I : ℂ) ^ 2 = -1), Complex.exp_add]; ring

/-- For $r \in \mathbb{R}$,

$$I_1'(r) =
  \int_{(0, 1]} -i\,\varphi_0''(-1/(it))\,t^2\,e^{-\pi i r}\,e^{-\pi r t}\,dt,$$

where $\varphi_0''$ is $\varphi_0$ extended by $0$ off $\mathbb{H}$ (`φ₀''`), and the integral
is a set integral over $(0, 1]$. -/
public lemma I₁'_eq_Ioc (r : ℝ) : I₁' r = ∫ (t : ℝ) in Ioc 0 1, -I
    * φ₀'' (-1 / (I * t)) * t ^ 2 * cexp (-π * I * r) * cexp (-π * r * t) := by
  simp [I₁'_eq, intervalIntegral.integral_of_le zero_le_one]

/-- For $r \in \mathbb{R}$,

$$I_2'(r) =
  \int_0^1 \varphi_0''(-1/(t+i))\,(t+i)^2\,e^{-\pi i r}\,e^{\pi i r t}\,e^{-\pi r}\,dt,$$

where $\varphi_0''$ is $\varphi_0$ extended by $0$ off $\mathbb{H}$ (`φ₀''`), and the integral
is an interval integral. -/
public lemma I₂'_eq (r : ℝ) : I₂' r = ∫ t in (0 : ℝ)..1, φ₀'' (-1 / (t + I))
    * (t + I) ^ 2 * cexp (-π * I * r) * cexp (π * I * r * t) * cexp (-π * r) := by
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [Φ₂, Φ₂', Φ₁', z₂'_eq_of_mem ht, show (-1 + (t : ℂ) + I + 1) = t + I from by ring,
    show ((π : ℂ) * I * r * (-1 + t + I)) = -π * I * r + π * I * r * t + -π * r by
      linear_combination ↑π * r * (I_sq : (I : ℂ) ^ 2 = -1), Complex.exp_add]; ring

/-- For $r \in \mathbb{R}$,

$$I_3'(r) =
  \int_0^1 -i\,\varphi_0''(-1/(it))\,t^2\,e^{\pi i r}\,e^{-\pi r t}\,dt,$$

where $\varphi_0''$ is $\varphi_0$ extended by $0$ off $\mathbb{H}$ (`φ₀''`), and the integral
is an interval integral. -/
public lemma I₃'_eq (r : ℝ) : I₃' r = ∫ t in (0 : ℝ)..1, -I
    * φ₀'' (-1 / (I * t)) * t ^ 2 * cexp (π * I * r) * cexp (-π * r * t) := by
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [Φ₃, Φ₃', z₃'_eq_of_mem ht, show (1 + I * (t : ℂ) - 1) = I * t from by ring, mul_pow,
    I_sq, show ((π : ℂ) * I * r * (1 + I * t)) = π * I * r + -π * r * t by
      linear_combination ↑π * r * t * (I_sq : (I : ℂ) ^ 2 = -1), Complex.exp_add]; ring

/-- For $r \in \mathbb{R}$,

$$I_4'(r) =
  \int_0^1 -\varphi_0''(-1/(-t+i))\,(-t+i)^2\,e^{\pi i r}\,e^{-\pi i r t}\,e^{-\pi r}\,dt,$$

where $\varphi_0''$ is $\varphi_0$ extended by $0$ off $\mathbb{H}$ (`φ₀''`), and the integral
is an interval integral. -/
public lemma I₄'_eq (r : ℝ) : I₄' r = ∫ t in (0 : ℝ)..1, -1 * φ₀'' (-1 / (-t + I))
    * (-t + I) ^ 2 * cexp (π * I * r) * cexp (-π * I * r * t) * cexp (-π * r) := by
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [Φ₄, Φ₄', Φ₃', z₄'_eq_of_mem ht, show ((1 : ℂ) - t + I - 1) = -t + I from by ring,
    show ((π : ℂ) * I * r * (1 - t + I)) = π * I * r + -π * I * r * t + -π * r by
      linear_combination ↑π * r * (I_sq : (I : ℂ) ^ 2 = -1), Complex.exp_add]; ring

/-- For $r \in \mathbb{R}$,

$$I_5'(r) =
  -2\int_0^1 -i\,\varphi_0''(-1/(it))\,t^2\,e^{-\pi r t}\,dt,$$

where $\varphi_0''$ is $\varphi_0$ extended by $0$ off $\mathbb{H}$ (`φ₀''`), and the integral
is an interval integral. -/
public lemma I₅'_eq (r : ℝ) : I₅' r = -2 * ∫ t in (0 : ℝ)..1, -I
    * φ₀'' (-1 / (I * t)) * t ^ 2 * cexp (-π * r * t) := by
  simp only [I₅', Φ₅, Φ₅']; congr 1
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [z₅'_eq_of_mem ht, mul_pow, I_sq, show ((π : ℂ) * I * r * (I * t)) = -π * r * t by
    linear_combination ↑π * r * t * (I_sq : (I : ℂ) ^ 2 = -1)]; ring

/-- For $r \in \mathbb{R}$,

$$I_5'(r) =
  -2\int_{(0, 1]} -i\,\varphi_0''(-1/(it))\,t^2\,e^{-\pi r t}\,dt,$$

where $\varphi_0''$ is $\varphi_0$ extended by $0$ off $\mathbb{H}$ (`φ₀''`), and the integral
is a set integral over $(0, 1]$. -/
public lemma I₅'_eq_Ioc (r : ℝ) : I₅' r = -2 * ∫ (t : ℝ) in Ioc 0 1, -I
    * φ₀'' (-1 / (I * t)) * t ^ 2 * cexp (-π * r * t) := by
  simp [I₅'_eq, intervalIntegral.integral_of_le zero_le_one]

/-- For $r \in \mathbb{R}$,

$$I_6'(r) =
  2\int_{[1, \infty)} i\,\varphi_0''(it)\,e^{-\pi r t}\,dt,$$

where $\varphi_0''$ is $\varphi_0$ extended by $0$ off $\mathbb{H}$ (`φ₀''`), and the integral
is a set integral over $[1, \infty)$, equal to $0$ when the integrand is not integrable. -/
public lemma I₆'_eq (r : ℝ) : I₆' r = 2 * ∫ t in Ici (1 : ℝ), I
    * φ₀'' (I * t) * cexp (-π * r * t) := by
  simp only [I₆', Φ₆, Φ₆']; congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun t ht => ?_
  rw [z₆'_eq_of_mem ht, show ((π : ℂ) * I * r * (I * t)) = -π * r * t by
      linear_combination ↑π * r * t * (I_sq : (I : ℂ) ^ 2 = -1)]; ring

end MagicFunction.a.RadialFunctions

end

open scoped Function Manifold
open MagicFunction.a.ComplexIntegrands MagicFunction.a.RealIntegrands UpperHalfPlane ContDiff

local notation "ℍ₀" => upperHalfPlaneSet
local notation "Holo(" f ")" => DifferentiableOn ℂ f ℍ₀

namespace MagicFunction.a.ComplexIntegrands

variable {r : ℝ}

private lemma mapsTo_smulAux' (g : GL (Fin 2) ℝ) :
    MapsTo (UpperHalfPlane.smulAux' g) ℍ₀ ℍ₀ := fun z hz => by
  simpa [upperHalfPlaneSet, UpperHalfPlane.smulAux] using
    (UpperHalfPlane.smulAux g ⟨z, by simpa [upperHalfPlaneSet] using hz⟩).2

/-- The function $\varphi_0''$ (`φ₀''`), Viazovska's $\varphi_0 = (E_2 E_4 - E_6)^2/\Delta$ on
$\mathbb{H}$ extended by $0$ to the rest of $\mathbb{C}$, is holomorphic on the open upper
half-plane $\{z \in \mathbb{C} : \operatorname{Im} z > 0\}$. -/
public theorem φ₀''_holo : Holo(φ₀'') := by
  have h_eq :
      EqOn φ₀'' (fun z => (F ∘ UpperHalfPlane.ofComplex) z / (Δ ∘ UpperHalfPlane.ofComplex) z) ℍ₀ :=
    fun z hz => by simp [φ₀''_def hz, F, φ₀, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  refine DifferentiableOn.congr ?_ h_eq
  exact (UpperHalfPlane.mdifferentiable_iff.mp F_holo).div
    (UpperHalfPlane.mdifferentiable_iff.mp Δ_mdifferentiable) fun z hz => by
    simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
        ModularForm.discriminant_ne_zero]

/-- The function $\varphi_2''$ (`φ₂''`), the function $\varphi_2' = E_4 (E_2 E_4 - E_6)/\Delta$ on
$\mathbb{H}$ extended by $0$ to the rest of $\mathbb{C}$, is holomorphic on the open upper
half-plane $\{z \in \mathbb{C} : \operatorname{Im} z > 0\}$. -/
public theorem φ₂''_holo : Holo(φ₂'') := by
  have hE₄ := (mdifferentiable_iff (f := (E₄ : ℍ → ℂ))).1 E₄.holo'
  refine ((hE₄.mul (((mdifferentiable_iff (f := E2)).1 E2_mdifferentiable).mul hE₄ |>.sub
      ((mdifferentiable_iff (f := (E₆ : ℍ → ℂ))).1 E₆.holo'))).div
    ((UpperHalfPlane.mdifferentiable_iff (f := (Δ : ℍ → ℂ))).1 Δ_mdifferentiable)
    (fun z hz => by
      simpa [UpperHalfPlane.ofComplex_apply_of_im_pos hz] using
        ModularForm.discriminant_ne_zero (UpperHalfPlane.ofComplex z))).congr fun z hz => ?_
  have hz' : 0 < z.im := by simpa [upperHalfPlaneSet] using hz
  simp [φ₂'', φ₂', hz', UpperHalfPlane.ofComplex_apply_of_im_pos hz']

/-- For every $r \in \mathbb{R}$, the integrand
$z \mapsto \varphi_0''(-1/(z+1))\,(z+1)^2\,e^{\pi i r z}$ (`Φ₁' r`) is holomorphic on the open
upper half-plane $\{z \in \mathbb{C} : \operatorname{Im} z > 0\}$; here $\varphi_0''$ is
$\varphi_0$ extended by $0$ off $\mathbb{H}$. -/
public theorem Φ₁'_holo : Holo(Φ₁' r) := by
  refine DifferentiableOn.mul ?_ (by fun_prop)
  refine DifferentiableOn.mul ?_ <| (differentiable_fun_id.differentiableOn.add_const 1).pow 2
  refine φ₀''_holo.comp ((differentiableOn_const (-1)).div (differentiableOn_id.add_const 1)
    fun z hz h0 => (ne_of_gt hz) (by simpa using congrArg Complex.im h0)) ?_
  let g : GL (Fin 2) ℝ := Units.mk (!![0, -1; 1, 1]) (!![1, 1; -1, 0])
    (by simp [Matrix.one_fin_two]) (by simp [Matrix.one_fin_two])
  exact MapsTo.congr (mapsTo_smulAux' g) fun _ _ ↦ by simp [smulAux', g, num, denom, σ]

/-- For every $r \in \mathbb{R}$, the integrand
$z \mapsto \varphi_0''(-1/(z+1))\,(z+1)^2\,e^{\pi i r z}$ (`Φ₁' r`) is infinitely
complex-differentiable ($C^\infty$ over $\mathbb{C}$) on the open upper half-plane
$\{z \in \mathbb{C} : \operatorname{Im} z > 0\}$. -/
public theorem Φ₁'_contDiffOn_ℂ : ContDiffOn ℂ ∞ (Φ₁' r) ℍ₀ :=
  Φ₁'_holo.contDiffOn isOpen_upperHalfPlaneSet

/-- For every $r \in \mathbb{R}$, the integrand
$z \mapsto \varphi_0''(-1/(z-1))\,(z-1)^2\,e^{\pi i r z}$ (`Φ₃' r`) is holomorphic on the open
upper half-plane $\{z \in \mathbb{C} : \operatorname{Im} z > 0\}$; here $\varphi_0''$ is
$\varphi_0$ extended by $0$ off $\mathbb{H}$. -/
public theorem Φ₃'_holo : Holo(Φ₃' r) := by
  refine DifferentiableOn.mul ?_ (by fun_prop)
  refine DifferentiableOn.mul ?_ <| (differentiable_fun_id.differentiableOn.sub_const 1).pow 2
  refine φ₀''_holo.comp ((differentiableOn_const (-1)).div (differentiableOn_id.sub_const 1)
    fun z hz h0 => (ne_of_gt hz) (by simpa using congrArg Complex.im h0)) ?_
  let g : GL (Fin 2) ℝ := Units.mk (!![0, -1; 1, -1]) (!![-1, 1; -1, 0])
    (by simp [Matrix.one_fin_two]) (by simp [Matrix.one_fin_two])
  exact MapsTo.congr (mapsTo_smulAux' g) fun _ _ ↦ by
    simp [smulAux', g, num, denom, σ, ← sub_eq_add_neg]

/-- For every $r \in \mathbb{R}$, the integrand
$z \mapsto \varphi_0''(-1/(z-1))\,(z-1)^2\,e^{\pi i r z}$ (`Φ₃' r`) is infinitely
complex-differentiable ($C^\infty$ over $\mathbb{C}$) on the open upper half-plane
$\{z \in \mathbb{C} : \operatorname{Im} z > 0\}$. -/
public theorem Φ₃'_contDiffOn_ℂ : ContDiffOn ℂ ∞ (Φ₃' r) ℍ₀ :=
  Φ₃'_holo.contDiffOn isOpen_upperHalfPlaneSet

/-- For every $r \in \mathbb{R}$, the integrand
$z \mapsto \varphi_0''(-1/(z-1))\,(z-1)^2\,e^{\pi i r z}$ (`Φ₃' r`) is smooth ($C^\infty$ over
$\mathbb{R}$) on the open upper half-plane $\{z \in \mathbb{C} : \operatorname{Im} z > 0\}$. -/
public theorem Φ₃'_contDiffOn : ContDiffOn ℝ ∞ (Φ₃' r) ℍ₀ :=
  ((Φ₃'_contDiffOn_ℂ (r := r))).restrict_scalars ℝ

/-- For every $r \in \mathbb{R}$, the integrand $z \mapsto \varphi_0''(z)\,e^{\pi i r z}$ (`Φ₆' r`)
is infinitely complex-differentiable ($C^\infty$ over $\mathbb{C}$) on the open upper half-plane
$\{z \in \mathbb{C} : \operatorname{Im} z > 0\}$; here $\varphi_0''$ is $\varphi_0$ extended by
$0$ off $\mathbb{H}$. -/
public theorem Φ₆'_contDiffOn_ℂ : ContDiffOn ℂ ∞ (Φ₆' r) ℍ₀ :=
  (((φ₀''_holo.mul (by fun_prop : DifferentiableOn ℂ
      (fun z : ℂ => cexp (π * (Complex.I : ℂ) * r * z)) ℍ₀)).congr fun _ _ => rfl :
    Holo(Φ₆' r))).contDiffOn isOpen_upperHalfPlaneSet

end MagicFunction.a.ComplexIntegrands

namespace MagicFunction.a.RealIntegrands

variable {r : ℝ}

/-- For every $r \in \mathbb{R}$, the real integrand $t \mapsto \Phi_2'(r, z_2'(t))$ (`Φ₂ r`) is
smooth ($C^\infty$) on $[0, 1]$. -/
public theorem Φ₂_contDiffOn : ContDiffOn ℝ ∞ (Φ₂ r) (Icc (0 : ℝ) 1) := by
  simpa [Φ₂_def, Φ₂', Function.comp_def] using
    (((Φ₁'_contDiffOn_ℂ (r := r))).restrict_scalars ℝ).comp
    (((contDiffOn_const.add ofRealCLM.contDiff.contDiffOn).add contDiffOn_const).congr
      fun y hy ↦ by simpa [add_assoc] using z₂'_eq_of_mem (t := y) hy) z₂'_mapsto

/-- For every $r \in \mathbb{R}$, the real integrand $t \mapsto -\Phi_4'(r, z_4'(t))$ (`Φ₄ r`) is
smooth ($C^\infty$) on $[0, 1]$. -/
public theorem Φ₄_contDiffOn : ContDiffOn ℝ ∞ (Φ₄ r) (Icc (0 : ℝ) 1) := by
  simpa [Φ₄_def, Φ₄', smul_eq_mul] using ContDiffOn.const_smul (c := (-1 : ℂ))
    ((Φ₃'_contDiffOn (r := r)).comp
      (((contDiffOn_const.sub ofRealCLM.contDiff.contDiffOn).add contDiffOn_const).congr
        fun y hy ↦ by simpa [sub_eq_add_neg, add_assoc] using z₄'_eq_of_mem (t := y) hy)
      z₄'_mapsto)

/-- For every $r \in \mathbb{R}$, the real integrand $t \mapsto i\,\Phi_6'(r, z_6'(t))$ (`Φ₆ r`) is
smooth ($C^\infty$) on $[1, \infty)$. -/
public theorem Φ₆_contDiffOn : ContDiffOn ℝ ∞ (Φ₆ r) (Ici (1 : ℝ)) := by
  simpa [Φ₆_def, smul_eq_mul] using ContDiffOn.const_smul (c := Complex.I)
    ((((Φ₆'_contDiffOn_ℂ (r := r))).restrict_scalars ℝ).comp
      ((contDiffOn_const.mul ofRealCLM.contDiff.contDiffOn).congr
        fun y hy ↦ by simpa using z₆'_eq_of_mem (t := y) hy)
      z₆'_mapsto)

end MagicFunction.a.RealIntegrands

end a_Basic_section

end MathlibExt.Geometry.SpherePacking
