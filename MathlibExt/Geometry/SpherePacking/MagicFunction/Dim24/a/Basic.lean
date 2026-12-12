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
`MathlibExt`; adapted to dimension 24 and weight -8 (the kernel `φ` of Cohn,
Kumar, Miller, Radchenko and Viazovska in place of Viazovska's `φ₀`); split the source file into
several files; adapted the proofs to the current Mathlib API and replaced helpers by Mathlib or
ATLAS declarations.
-/

module

public import MathlibExt.Analysis.Distribution.RadialSchwartzCutoff
public import MathlibExt.Geometry.SpherePacking.MagicFunction.IntegralParametrisations
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Measure
public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.Expansions
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# The contour integrals defining the `+1` Fourier eigenfunction in dimension 24

Cohn, Kumar, Miller, Radchenko and Viazovska define the `+1` eigenfunction `a` of the
24-dimensional magic function, for `u = ‖x‖² = r²`, by [CKMRV, (2.6)]

`a(u) = ∫_{-1}^{i} φ(-1/(z+1)) (z+1)¹⁰ e^{πiuz} dz + ∫_{1}^{i} φ(-1/(z-1)) (z-1)¹⁰ e^{πiuz} dz`
`     - 2 ∫_{0}^{i} φ(-1/z) z¹⁰ e^{πiuz} dz + 2 ∫_{i}^{i∞} φ(z) e^{πiuz} dz`,

where `φ = φ₂₄` is the weight `-8` quasimodular kernel of [CKMRV, (2.1)]. We split the first two
contours at `-1 + i` and `1 + i`, giving six pieces `I₂₄₁'`, ..., `I₂₄₆'` along the
parametrisations `z₁'`, ..., `z₆'`, exactly as in the 8-dimensional construction.

## Main definitions

* `a.ComplexIntegrands.Φ₁'`, ..., `Φ₆'`: the complex integrands.
* `I₂₄₁'`, ..., `I₂₄₆'`: the six scalar contour integrals.
* `a₂₄'`: their sum, the radial profile of `a` in the variable `u = ‖x‖²`.

## Main statements

* `I₂₄₁'_eq`, ..., `I₂₄₆'_eq`: explicit real-variable formulas for the six pieces.
* `φ₂₄''_holo`: `φ₂₄''` is holomorphic on the upper half-plane.
* `φ₂₄''_add_one`: `φ₂₄''` is `1`-periodic on the upper half-plane.
* `exists_pos_norm_φ₂₄''_le`: `‖φ₂₄'' z‖ ≤ C e^{-2π Im z}` for `Im z > 1/2`, with `C > 0`.

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Section 2.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24

open scoped UpperHalfPlane
open Set Complex Real MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations

noncomputable section

/-! ### Properties of the kernel `φ₂₄''` -/

/-- The kernel $\varphi$ of [CKMRV, (2.1)], extended by $0$ outside the upper half-plane
(`φ₂₄''`), is holomorphic on $\mathbb{H} = \{z \in \mathbb{C} : \operatorname{Im} z > 0\}$. -/
public theorem φ₂₄''_holo : DifferentiableOn ℂ φ₂₄'' UpperHalfPlane.upperHalfPlaneSet :=
  (UpperHalfPlane.mdifferentiable_iff.mp φ₂₄_mdifferentiable).congr fun z hz => by
    have hz' : 0 < z.im := hz
    simp [φ₂₄'', hz', UpperHalfPlane.ofComplex_apply_of_im_pos hz']

/-- For $z \in \mathbb{C}$ with $\operatorname{Im} z > 0$, $\varphi(z + 1) = \varphi(z)$, where
$\varphi$ is `φ₂₄''`, the kernel of [CKMRV, (2.1)] extended by $0$ outside $\mathbb{H}$. -/
public theorem φ₂₄''_add_one (z : ℂ) (hz : 0 < z.im) : φ₂₄'' (z + 1) = φ₂₄'' z := by
  have h1 : 0 < (z + 1).im := by simpa using hz
  have hv : (⟨z + 1, h1⟩ : ℍ) = (1 : ℝ) +ᵥ (⟨z, hz⟩ : ℍ) := by
    ext
    simp [add_comm]
  have e1 : φ₂₄'' (z + 1) = φ₂₄ ⟨z + 1, h1⟩ := φ₂₄''_coe ⟨z + 1, h1⟩
  have e2 : φ₂₄'' z = φ₂₄ ⟨z, hz⟩ := φ₂₄''_coe ⟨z, hz⟩
  rw [e1, e2, hv, φ₂₄_periodic]

/-- There is a constant $C_0 > 0$ such that
$\lvert\varphi(z)\rvert \le C_0\, e^{-2\pi \operatorname{Im} z}$ for every $z \in \mathbb{C}$ with
$\operatorname{Im} z > 1/2$, where $\varphi$ is `φ₂₄''`, the kernel of [CKMRV, (2.1)] extended by
$0$ outside $\mathbb{H}$ (compare `norm_φ₂₄''_le`, the same bound with a real constant). -/
public theorem exists_pos_norm_φ₂₄''_le :
    ∃ C₀ > 0, ∀ z : ℂ, 1 / 2 < z.im → ‖φ₂₄'' z‖ ≤ C₀ * rexp (-2 * π * z.im) := by
  obtain ⟨C, hC⟩ := norm_φ₂₄''_le
  refine ⟨max C 1, by positivity, fun z hz => (hC z hz).trans ?_⟩
  gcongr
  exact le_max_left _ _

/-- Let $C_0 \ge 0$. If $\lvert\varphi(w)\rvert \le C_0\, e^{-2\pi \operatorname{Im} w}$ for
every $w \in \mathbb{C}$ with $\operatorname{Im} w > 1/2$, then
$\lvert\varphi(z)\rvert \le C_0\, e^{-\pi}$ for every $z \in \mathbb{C}$ with
$\operatorname{Im} z > 1/2$. Here $\varphi$ is `φ₂₄''`, the kernel of [CKMRV, (2.1)] extended
by $0$ outside $\mathbb{H}$. -/
public theorem norm_φ₂₄''_le_mul_exp_neg_pi {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (h : ∀ z : ℂ, 1 / 2 < z.im → ‖φ₂₄'' z‖ ≤ C₀ * rexp (-2 * π * z.im)) {z : ℂ}
    (hz : 1 / 2 < z.im) : ‖φ₂₄'' z‖ ≤ C₀ * rexp (-π) := by
  refine (h z hz).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₀)
  nlinarith [Real.pi_pos]

/-- The imaginary unit satisfies $i^{10} = -1$. -/
public lemma I_pow_ten : (I : ℂ) ^ 10 = -1 := by
  rw [show (10 : ℕ) = 2 * 5 from rfl, pow_mul, I_sq]
  norm_num

variable (r : ℝ)

namespace a.ComplexIntegrands

/-- For real $r$, the integrand $z \mapsto \varphi(-1/(z + 1))\,(z + 1)^{10}\,e^{\pi i r z}$ on
$\mathbb{C}$ of `I₂₄₁'` and `I₂₄₂'` [CKMRV, (2.6)], where $\varphi$ is `φ₂₄''`, the kernel of
[CKMRV, (2.1)] extended by $0$ outside $\mathbb{H}$. -/
@[expose] public def Φ₁' : ℂ → ℂ :=
  fun z ↦ φ₂₄'' (-1 / (z + 1)) * (z + 1) ^ 10 * cexp (π * I * r * (z : ℂ))
/-- For real $r$, `Φ₂' r` is `Φ₁' r`, the integrand
$z \mapsto \varphi(-1/(z + 1))\,(z + 1)^{10}\,e^{\pi i r z}$ with $\varphi$ = `φ₂₄''`; the copy
keeps the indexing of the six contour pieces uniform. -/
@[expose] public def Φ₂' : ℂ → ℂ := Φ₁' r
/-- For real $r$, the integrand $z \mapsto \varphi(-1/(z - 1))\,(z - 1)^{10}\,e^{\pi i r z}$ on
$\mathbb{C}$ of `I₂₄₃'` and `I₂₄₄'` [CKMRV, (2.6)], where $\varphi$ is `φ₂₄''`, the kernel of
[CKMRV, (2.1)] extended by $0$ outside $\mathbb{H}$. -/
@[expose] public def Φ₃' : ℂ → ℂ :=
  fun z ↦ φ₂₄'' (-1 / (z - 1)) * (z - 1) ^ 10 * cexp (π * I * r * (z : ℂ))
/-- For real $r$, `Φ₄' r` is `Φ₃' r`, the integrand
$z \mapsto \varphi(-1/(z - 1))\,(z - 1)^{10}\,e^{\pi i r z}$ with $\varphi$ = `φ₂₄''`; the copy
keeps the indexing of the six contour pieces uniform. -/
@[expose] public def Φ₄' : ℂ → ℂ := Φ₃' r
/-- For real $r$, the integrand $z \mapsto \varphi(-1/z)\,z^{10}\,e^{\pi i r z}$ on $\mathbb{C}$ of
`I₂₄₅'` [CKMRV, (2.6)], where $\varphi$ is `φ₂₄''`, the kernel of [CKMRV, (2.1)] extended by $0$
outside $\mathbb{H}$. -/
@[expose] public def Φ₅' : ℂ → ℂ :=
  fun z ↦ φ₂₄'' (-1 / z) * z ^ 10 * cexp (π * I * r * (z : ℂ))
/-- For real $r$, the integrand $z \mapsto \varphi(z)\,e^{\pi i r z}$ on $\mathbb{C}$ of `I₂₄₆'`
[CKMRV, (2.6)], where $\varphi$ is `φ₂₄''`, the kernel of [CKMRV, (2.1)] extended by $0$ outside
$\mathbb{H}$. -/
@[expose] public def Φ₆' : ℂ → ℂ := fun z ↦ φ₂₄'' z * cexp (π * I * r * (z : ℂ))

end a.ComplexIntegrands

namespace a.RealIntegrands

open a.ComplexIntegrands

/-- For real $r$, the real integrand $t \mapsto i\,\Phi_1'(z_1'(t))$ along the segment from $-1$ to
$-1 + i$, where $\Phi_1'$ is `Φ₁' r` and $z_1'(t) = -1 + it$ with $t$ clamped to $[0, 1]$
(`z₁'`). -/
@[expose] public def Φ₁ : ℝ → ℂ := fun t ↦ I * Φ₁' r (z₁' t)
/-- For real $r$, the real integrand $t \mapsto \Phi_2'(z_2'(t))$ along the segment from $-1 + i$
to $i$, where $\Phi_2'$ is `Φ₂' r` and $z_2'(t) = -1 + t + i$ with $t$ clamped to $[0, 1]$
(`z₂'`). -/
@[expose] public def Φ₂ : ℝ → ℂ := fun t ↦ Φ₂' r (z₂' t)
/-- For real $r$, the real integrand $t \mapsto i\,\Phi_3'(z_3'(t))$ along the segment from $1$ to
$1 + i$, where $\Phi_3'$ is `Φ₃' r` and $z_3'(t) = 1 + it$ with $t$ clamped to $[0, 1]$
(`z₃'`). -/
@[expose] public def Φ₃ : ℝ → ℂ := fun t ↦ I * Φ₃' r (z₃' t)
/-- For real $r$, the real integrand $t \mapsto -\Phi_4'(z_4'(t))$ along the segment from $1 + i$
to $i$, where $\Phi_4'$ is `Φ₄' r` and $z_4'(t) = 1 - t + i$ with $t$ clamped to $[0, 1]$
(`z₄'`). -/
@[expose] public def Φ₄ : ℝ → ℂ := fun t ↦ -1 * Φ₄' r (z₄' t)
/-- For real $r$, the real integrand $t \mapsto i\,\Phi_5'(z_5'(t))$ along the segment from $0$ to
$i$, where $\Phi_5'$ is `Φ₅' r` and $z_5'(t) = it$ with $t$ clamped to $[0, 1]$ (`z₅'`). -/
@[expose] public def Φ₅ : ℝ → ℂ := fun t ↦ I * Φ₅' r (z₅' t)
/-- For real $r$, the real integrand $t \mapsto i\,\Phi_6'(z_6'(t))$ along the ray from $i$ to
$i\infty$, where $\Phi_6'$ is `Φ₆' r` and $z_6'(t) = i \max(t, 1)$ (`z₆'`). -/
@[expose] public def Φ₆ : ℝ → ℂ := fun t ↦ I * Φ₆' r (z₆' t)

/-- For real $r$, `Φ₁ r` is the function $t \mapsto i\,\Phi_1'(z_1'(t))$, where $\Phi_1'$ is
`Φ₁' r` and $z_1'$ is `z₁'`. -/
@[simp] public lemma Φ₁_def : Φ₁ r = fun t ↦ I * Φ₁' r (z₁' t) := rfl
/-- For real $r$, `Φ₂ r` is the function $t \mapsto \Phi_2'(z_2'(t))$, where $\Phi_2'$ is `Φ₂' r`
and $z_2'$ is `z₂'`. -/
@[simp] public lemma Φ₂_def : Φ₂ r = fun t ↦ Φ₂' r (z₂' t) := rfl
/-- For real $r$, `Φ₃ r` is the function $t \mapsto i\,\Phi_3'(z_3'(t))$, where $\Phi_3'$ is
`Φ₃' r` and $z_3'$ is `z₃'`. -/
@[simp] public lemma Φ₃_def : Φ₃ r = fun t ↦ I * Φ₃' r (z₃' t) := rfl
/-- For real $r$, `Φ₄ r` is the function $t \mapsto -\Phi_4'(z_4'(t))$, where $\Phi_4'$ is
`Φ₄' r` and $z_4'$ is `z₄'`. -/
@[simp] public lemma Φ₄_def : Φ₄ r = fun t ↦ -1 * Φ₄' r (z₄' t) := rfl
/-- For real $r$, `Φ₆ r` is the function $t \mapsto i\,\Phi_6'(z_6'(t))$, where $\Phi_6'$ is
`Φ₆' r` and $z_6'$ is `z₆'`. -/
@[simp] public lemma Φ₆_def : Φ₆ r = fun t ↦ I * Φ₆' r (z₆' t) := rfl

end a.RealIntegrands

open a.RealIntegrands

/-- For real $r$, the contour piece $\int_0^1 i\,\Phi_1'(-1 + it)\,dt$ of [CKMRV, (2.6)], the
integral of $\Phi_1'$ = `Φ₁' r` along the segment from $-1$ to $-1 + i$. -/
@[expose] public def I₂₄₁' : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..1, Φ₁ x t
/-- For real $r$, the contour piece $\int_0^1 \Phi_1'(-1 + t + i)\,dt$ of [CKMRV, (2.6)], the
integral of $\Phi_1'$ = `Φ₁' r` along the segment from $-1 + i$ to $i$. -/
@[expose] public def I₂₄₂' : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..1, Φ₂ x t
/-- For real $r$, the contour piece $\int_0^1 i\,\Phi_3'(1 + it)\,dt$ of [CKMRV, (2.6)], the
integral of $\Phi_3'$ = `Φ₃' r` along the segment from $1$ to $1 + i$. -/
@[expose] public def I₂₄₃' : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..1, Φ₃ x t
/-- For real $r$, the contour piece $-\int_0^1 \Phi_3'(1 - t + i)\,dt$ of [CKMRV, (2.6)], the
integral of $\Phi_3'$ = `Φ₃' r` along the segment from $1 + i$ to $i$. -/
@[expose] public def I₂₄₄' : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..1, Φ₄ x t
/-- For real $r$, the contour piece $-2 \int_0^1 i\,\Phi_5'(it)\,dt$ of [CKMRV, (2.6)], $-2$ times
the integral of $\Phi_5'$ = `Φ₅' r` along the segment from $0$ to $i$. -/
@[expose] public def I₂₄₅' : ℝ → ℂ := fun x ↦ -2 * ∫ t in (0 : ℝ)..1, Φ₅ x t
/-- For real $r$, the contour piece $2 \int_{[1, \infty)} i\,\Phi_6'(it)\,dt$ of [CKMRV, (2.6)],
twice the integral of $\Phi_6'$ = `Φ₆' r` along the ray from $i$ to $i\infty$ (a Lebesgue
integral, which is $0$ when the integrand is not integrable). -/
@[expose] public def I₂₄₆' : ℝ → ℂ := fun x ↦ 2 * ∫ t in Ici (1 : ℝ), Φ₆ x t

/-- For real $r$, the sum at $r$ of the six contour pieces `I₂₄₁'`, `I₂₄₂'`, `I₂₄₃'`, `I₂₄₄'`,
`I₂₄₅'` and `I₂₄₆'`: the radial profile of the $+1$ Fourier eigenfunction $a$ of [CKMRV, (2.6)],
in the variable $r = \lVert x\rVert^2$. -/
@[expose] public def a₂₄' : ℝ → ℂ :=
  fun x ↦ I₂₄₁' x + I₂₄₂' x + I₂₄₃' x + I₂₄₄' x + I₂₄₅' x + I₂₄₆' x

open intervalIntegral
open a.ComplexIntegrands

/-- For real $r$, `I₂₄₁' r` equals
$\int_0^1 -i\,\varphi(-1/(it))\,t^{10}\,e^{-\pi i r}\,e^{-\pi r t}\,dt$, where $\varphi$ is
`φ₂₄''`, the kernel of [CKMRV, (2.1)] extended by $0$ outside $\mathbb{H}$. -/
public lemma I₂₄₁'_eq (r : ℝ) : I₂₄₁' r = ∫ t in (0 : ℝ)..1, -I
    * φ₂₄'' (-1 / (I * t)) * t ^ 10 * cexp (-π * I * r) * cexp (-π * r * t) := by
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [Φ₁, Φ₁', z₁'_eq_of_mem ht, show ((-1 : ℂ) + I * t + 1) = I * t by ring, mul_pow,
    I_pow_ten, show ((π : ℂ) * I * r * (-1 + I * t)) = -π * I * r + -π * r * t by
      linear_combination ↑π * r * t * (I_sq : (I : ℂ) ^ 2 = -1), Complex.exp_add]; ring

/-- For real $r$, `I₂₄₁' r` equals the integral over $(0, 1]$ of
$t \mapsto -i\,\varphi(-1/(it))\,t^{10}\,e^{-\pi i r}\,e^{-\pi r t}$, where $\varphi$ is
`φ₂₄''`, the kernel of [CKMRV, (2.1)] extended by $0$ outside $\mathbb{H}$. -/
public lemma I₂₄₁'_eq_Ioc (r : ℝ) : I₂₄₁' r = ∫ (t : ℝ) in Ioc 0 1, -I
    * φ₂₄'' (-1 / (I * t)) * t ^ 10 * cexp (-π * I * r) * cexp (-π * r * t) := by
  simp [I₂₄₁'_eq, intervalIntegral.integral_of_le zero_le_one]

/-- For real $r$, `I₂₄₂' r` equals
$\int_0^1 \varphi(-1/(t + i))\,(t + i)^{10}\,e^{-\pi i r}\,e^{\pi i r t}\,e^{-\pi r}\,dt$, where
$\varphi$ is `φ₂₄''`, the kernel of [CKMRV, (2.1)] extended by $0$ outside $\mathbb{H}$. -/
public lemma I₂₄₂'_eq (r : ℝ) : I₂₄₂' r = ∫ t in (0 : ℝ)..1, φ₂₄'' (-1 / (t + I))
    * (t + I) ^ 10 * cexp (-π * I * r) * cexp (π * I * r * t) * cexp (-π * r) := by
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [Φ₂, Φ₂', Φ₁', z₂'_eq_of_mem ht, show (-1 + (t : ℂ) + I + 1) = t + I from by ring,
    show ((π : ℂ) * I * r * (-1 + t + I)) = -π * I * r + π * I * r * t + -π * r by
      linear_combination ↑π * r * (I_sq : (I : ℂ) ^ 2 = -1), Complex.exp_add]; ring

/-- For real $r$, `I₂₄₃' r` equals
$\int_0^1 -i\,\varphi(-1/(it))\,t^{10}\,e^{\pi i r}\,e^{-\pi r t}\,dt$, where $\varphi$ is
`φ₂₄''`, the kernel of [CKMRV, (2.1)] extended by $0$ outside $\mathbb{H}$. -/
public lemma I₂₄₃'_eq (r : ℝ) : I₂₄₃' r = ∫ t in (0 : ℝ)..1, -I
    * φ₂₄'' (-1 / (I * t)) * t ^ 10 * cexp (π * I * r) * cexp (-π * r * t) := by
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [Φ₃, Φ₃', z₃'_eq_of_mem ht, show (1 + I * (t : ℂ) - 1) = I * t from by ring, mul_pow,
    I_pow_ten, show ((π : ℂ) * I * r * (1 + I * t)) = π * I * r + -π * r * t by
      linear_combination ↑π * r * t * (I_sq : (I : ℂ) ^ 2 = -1), Complex.exp_add]; ring

/-- For real $r$, `I₂₄₄' r` equals
$\int_0^1 -\varphi(-1/(-t + i))\,(-t + i)^{10}\,e^{\pi i r}\,e^{-\pi i r t}\,e^{-\pi r}\,dt$,
where $\varphi$ is `φ₂₄''`, the kernel of [CKMRV, (2.1)] extended by $0$ outside
$\mathbb{H}$. -/
public lemma I₂₄₄'_eq (r : ℝ) : I₂₄₄' r = ∫ t in (0 : ℝ)..1, -1 * φ₂₄'' (-1 / (-t + I))
    * (-t + I) ^ 10 * cexp (π * I * r) * cexp (-π * I * r * t) * cexp (-π * r) := by
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [Φ₄, Φ₄', Φ₃', z₄'_eq_of_mem ht, show ((1 : ℂ) - t + I - 1) = -t + I from by ring,
    show ((π : ℂ) * I * r * (1 - t + I)) = π * I * r + -π * I * r * t + -π * r by
      linear_combination ↑π * r * (I_sq : (I : ℂ) ^ 2 = -1), Complex.exp_add]; ring

/-- For real $r$, `I₂₄₅' r` equals
$-2 \int_0^1 -i\,\varphi(-1/(it))\,t^{10}\,e^{-\pi r t}\,dt$, where $\varphi$ is `φ₂₄''`, the
kernel of [CKMRV, (2.1)] extended by $0$ outside $\mathbb{H}$. -/
public lemma I₂₄₅'_eq (r : ℝ) : I₂₄₅' r = -2 * ∫ t in (0 : ℝ)..1, -I
    * φ₂₄'' (-1 / (I * t)) * t ^ 10 * cexp (-π * r * t) := by
  simp only [I₂₄₅', Φ₅, Φ₅']; congr 1
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [z₅'_eq_of_mem ht, mul_pow, I_pow_ten, show ((π : ℂ) * I * r * (I * t)) = -π * r * t by
    linear_combination ↑π * r * t * (I_sq : (I : ℂ) ^ 2 = -1)]; ring

/-- For real $r$, `I₂₄₅' r` equals $-2$ times the integral over $(0, 1]$ of
$t \mapsto -i\,\varphi(-1/(it))\,t^{10}\,e^{-\pi r t}$, where $\varphi$ is `φ₂₄''`, the kernel
of [CKMRV, (2.1)] extended by $0$ outside $\mathbb{H}$. -/
public lemma I₂₄₅'_eq_Ioc (r : ℝ) : I₂₄₅' r = -2 * ∫ (t : ℝ) in Ioc 0 1, -I
    * φ₂₄'' (-1 / (I * t)) * t ^ 10 * cexp (-π * r * t) := by
  simp [I₂₄₅'_eq, intervalIntegral.integral_of_le zero_le_one]

/-- For real $r$, `I₂₄₆' r` equals $2 \int_{[1, \infty)} i\,\varphi(it)\,e^{-\pi r t}\,dt$ (a
Lebesgue integral, $0$ when the integrand is not integrable), where $\varphi$ is `φ₂₄''`, the
kernel of [CKMRV, (2.1)] extended by $0$ outside $\mathbb{H}$. -/
public lemma I₂₄₆'_eq (r : ℝ) : I₂₄₆' r = 2 * ∫ t in Ici (1 : ℝ), I
    * φ₂₄'' (I * t) * cexp (-π * r * t) := by
  simp only [I₂₄₆', Φ₆, Φ₆']; congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun t ht => ?_
  rw [z₆'_eq_of_mem ht, show ((π : ℂ) * I * r * (I * t)) = -π * r * t by
      linear_combination ↑π * r * t * (I_sq : (I : ℂ) ^ 2 = -1)]; ring

end

/-! ### Holomorphy and smoothness of the integrands -/

open scoped Function Manifold ContDiff
open a.ComplexIntegrands a.RealIntegrands UpperHalfPlane

local notation "ℍ₀" => upperHalfPlaneSet
local notation "Holo(" f ")" => DifferentiableOn ℂ f ℍ₀

namespace a.ComplexIntegrands

variable {r : ℝ}

private lemma mapsTo_smulAux' (g : GL (Fin 2) ℝ) :
    MapsTo (UpperHalfPlane.smulAux' g) ℍ₀ ℍ₀ := fun z hz => by
  simpa [upperHalfPlaneSet, UpperHalfPlane.smulAux] using
    (UpperHalfPlane.smulAux g ⟨z, by simpa [upperHalfPlaneSet] using hz⟩).2

/-- For real $r$, the integrand `Φ₁' r`,
$z \mapsto \varphi(-1/(z + 1))\,(z + 1)^{10}\,e^{\pi i r z}$ with $\varphi$ = `φ₂₄''`, is
holomorphic on the upper half-plane $\mathbb{H}$. -/
public theorem Φ₁'_holo : Holo(Φ₁' r) := by
  refine DifferentiableOn.mul ?_ (by fun_prop)
  refine DifferentiableOn.mul ?_ <| (differentiable_fun_id.differentiableOn.add_const 1).pow 10
  refine φ₂₄''_holo.comp ((differentiableOn_const (-1)).div (differentiableOn_id.add_const 1)
    fun z hz h0 => (ne_of_gt hz) (by simpa using congrArg Complex.im h0)) ?_
  let g : GL (Fin 2) ℝ := Units.mk (!![0, -1; 1, 1]) (!![1, 1; -1, 0])
    (by simp [Matrix.one_fin_two]) (by simp [Matrix.one_fin_two])
  exact MapsTo.congr (mapsTo_smulAux' g) fun _ _ ↦ by simp [smulAux', g, num, denom, σ]

/-- For real $r$, the integrand `Φ₁' r`,
$z \mapsto \varphi(-1/(z + 1))\,(z + 1)^{10}\,e^{\pi i r z}$ with $\varphi$ = `φ₂₄''`, is
infinitely differentiable over $\mathbb{C}$ on the upper half-plane $\mathbb{H}$. -/
public theorem Φ₁'_contDiffOn_ℂ : ContDiffOn ℂ ∞ (Φ₁' r) ℍ₀ :=
  Φ₁'_holo.contDiffOn isOpen_upperHalfPlaneSet

/-- For real $r$, the integrand `Φ₃' r`,
$z \mapsto \varphi(-1/(z - 1))\,(z - 1)^{10}\,e^{\pi i r z}$ with $\varphi$ = `φ₂₄''`, is
holomorphic on the upper half-plane $\mathbb{H}$. -/
public theorem Φ₃'_holo : Holo(Φ₃' r) := by
  refine DifferentiableOn.mul ?_ (by fun_prop)
  refine DifferentiableOn.mul ?_ <| (differentiable_fun_id.differentiableOn.sub_const 1).pow 10
  refine φ₂₄''_holo.comp ((differentiableOn_const (-1)).div (differentiableOn_id.sub_const 1)
    fun z hz h0 => (ne_of_gt hz) (by simpa using congrArg Complex.im h0)) ?_
  let g : GL (Fin 2) ℝ := Units.mk (!![0, -1; 1, -1]) (!![-1, 1; -1, 0])
    (by simp [Matrix.one_fin_two]) (by simp [Matrix.one_fin_two])
  exact MapsTo.congr (mapsTo_smulAux' g) fun _ _ ↦ by
    simp [smulAux', g, num, denom, σ, ← sub_eq_add_neg]

/-- For real $r$, the integrand `Φ₃' r`,
$z \mapsto \varphi(-1/(z - 1))\,(z - 1)^{10}\,e^{\pi i r z}$ with $\varphi$ = `φ₂₄''`, is
infinitely differentiable over $\mathbb{C}$ on the upper half-plane $\mathbb{H}$. -/
public theorem Φ₃'_contDiffOn_ℂ : ContDiffOn ℂ ∞ (Φ₃' r) ℍ₀ :=
  Φ₃'_holo.contDiffOn isOpen_upperHalfPlaneSet

/-- For real $r$, the integrand `Φ₃' r`,
$z \mapsto \varphi(-1/(z - 1))\,(z - 1)^{10}\,e^{\pi i r z}$ with $\varphi$ = `φ₂₄''`, is
infinitely differentiable over $\mathbb{R}$ on the upper half-plane $\mathbb{H}$, viewing
$\mathbb{C}$ as a real vector space. -/
public theorem Φ₃'_contDiffOn : ContDiffOn ℝ ∞ (Φ₃' r) ℍ₀ :=
  ((Φ₃'_contDiffOn_ℂ (r := r))).restrict_scalars ℝ

/-- For real $r$, the integrand `Φ₆' r`, $z \mapsto \varphi(z)\,e^{\pi i r z}$ with
$\varphi$ = `φ₂₄''`, is infinitely differentiable over $\mathbb{C}$ on the upper half-plane
$\mathbb{H}$. -/
public theorem Φ₆'_contDiffOn_ℂ : ContDiffOn ℂ ∞ (Φ₆' r) ℍ₀ :=
  (((φ₂₄''_holo.mul (by fun_prop : DifferentiableOn ℂ
      (fun z : ℂ => cexp (π * (Complex.I : ℂ) * r * z)) ℍ₀)).congr fun _ _ => rfl :
    Holo(Φ₆' r))).contDiffOn isOpen_upperHalfPlaneSet

end a.ComplexIntegrands

namespace a.RealIntegrands

variable {r : ℝ}

/-- For real $r$, the real integrand `Φ₂ r`, $t \mapsto \Phi_2'(z_2'(t))$ with $\Phi_2'$ =
`Φ₂' r` and $z_2'$ = `z₂'`, is infinitely differentiable on $[0, 1]$. -/
public theorem Φ₂_contDiffOn : ContDiffOn ℝ ∞ (Φ₂ r) (Icc (0 : ℝ) 1) := by
  simpa [Φ₂_def, Φ₂', Function.comp_def] using
    (((Φ₁'_contDiffOn_ℂ (r := r))).restrict_scalars ℝ).comp
    (((contDiffOn_const.add ofRealCLM.contDiff.contDiffOn).add contDiffOn_const).congr
      fun y hy ↦ by simpa [add_assoc] using z₂'_eq_of_mem (t := y) hy) z₂'_mapsto

/-- For real $r$, the real integrand `Φ₄ r`, $t \mapsto -\Phi_4'(z_4'(t))$ with $\Phi_4'$ =
`Φ₄' r` and $z_4'$ = `z₄'`, is infinitely differentiable on $[0, 1]$. -/
public theorem Φ₄_contDiffOn : ContDiffOn ℝ ∞ (Φ₄ r) (Icc (0 : ℝ) 1) := by
  simpa [Φ₄_def, Φ₄', smul_eq_mul] using ContDiffOn.const_smul (c := (-1 : ℂ))
    ((Φ₃'_contDiffOn (r := r)).comp
      (((contDiffOn_const.sub ofRealCLM.contDiff.contDiffOn).add contDiffOn_const).congr
        fun y hy ↦ by simpa [sub_eq_add_neg, add_assoc] using z₄'_eq_of_mem (t := y) hy)
      z₄'_mapsto)

/-- For real $r$, the real integrand `Φ₆ r`, $t \mapsto i\,\Phi_6'(z_6'(t))$ with $\Phi_6'$ =
`Φ₆' r` and $z_6'$ = `z₆'`, is infinitely differentiable on $[1, \infty)$. -/
public theorem Φ₆_contDiffOn : ContDiffOn ℝ ∞ (Φ₆ r) (Ici (1 : ℝ)) := by
  simpa [Φ₆_def, smul_eq_mul] using ContDiffOn.const_smul (c := Complex.I)
    ((((Φ₆'_contDiffOn_ℂ (r := r))).restrict_scalars ℝ).comp
      ((contDiffOn_const.mul ofRealCLM.contDiff.contDiffOn).congr
        fun y hy ↦ by simpa using z₆'_eq_of_mem (t := y) hy)
      z₆'_mapsto)

end a.RealIntegrands

end MathlibExt.Geometry.SpherePacking.Dim24
