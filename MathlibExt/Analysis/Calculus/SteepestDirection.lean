/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# The gradient and steepest ascent

Let $f$ be real-valued and differentiable at $x$ in a real Hilbert space. If $g=\nabla f(x)$ is
nonzero, the shortfall of the directional derivative in a unit direction $u$ from its maximum is
$\lVert g\rVert/2$ times the squared distance from $u$ to $g/\lVert g\rVert$. If $g=0$, every unit
directional derivative is zero.
-/

public section

open Set
open scoped Gradient RealInnerProductSpace

namespace SteepestDirection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {x u : E}

/-- **Directional derivative deficit.**
Suppose $f$ is differentiable at $x$ in a real Hilbert space and $u$ is a unit vector. Let
$v=\nabla f(x)$, and let $D_u f(x)$ denote the derivative at zero of $t\mapsto f(x+tu)$. Then
$\|v\|-D_u f(x)=\tfrac12\|v\|\,\|u-\|v\|^{-1}v\|^2$. The normalized vector is taken to be
zero when $v=0$, so the formula includes critical points.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3.3, pp. 41–42.
The source identifies the largest unit directional derivative when the gradient is nonzero in
Euclidean space. The exact deficit identity in a real Hilbert space is derived here. -/
theorem norm_gradient_sub_lineDeriv_eq (hf : DifferentiableAt ℝ f x) (hu : ‖u‖ = 1) :
    ‖∇ f x‖ - lineDeriv ℝ f x u = (‖∇ f x‖ / 2) * ‖u - ‖∇ f x‖⁻¹ • ∇ f x‖ ^ 2 := by
  rw [hf.lineDeriv_eq_fderiv, ← inner_gradient_left]
  by_cases hv : ∇ f x = 0
  · simp [hv]
  · have hn := norm_ne_zero_iff.mpr hv
    have hunit : ‖‖∇ f x‖⁻¹ • ∇ f x‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
    rw [norm_sub_sq_real, hu, hunit, real_inner_smul_right, real_inner_comm u (∇ f x)]
    field_simp
    ring

/-- **When a unit direction attains the gradient norm.**
Let $f$ be differentiable at $x$ in a real Hilbert space and let $u$ have norm one. The
directional derivative $D_u f(x)$ equals $\|\nabla f(x)\|$ exactly when the gradient is zero or
$u$ is the gradient divided by its norm. Here $D_u f(x)$ differentiates $f(x+tu)$ at $t=0$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3.3, p. 42.
The source gives the attaining direction in Euclidean space for nonzero gradient. The
characterization including zero gradient in a real Hilbert space is derived here. -/
theorem lineDeriv_eq_norm_gradient_iff (hf : DifferentiableAt ℝ f x) (hu : ‖u‖ = 1) :
    lineDeriv ℝ f x u = ‖∇ f x‖ ↔ ∇ f x = 0 ∨ u = ‖∇ f x‖⁻¹ • ∇ f x := by
  have H := norm_gradient_sub_lineDeriv_eq hf hu
  constructor
  · intro he
    rw [he, sub_self, eq_comm, mul_eq_zero] at H
    simpa [sub_eq_zero] using H
  · rintro (hv | he)
    · rw [hv, norm_zero, zero_div, zero_mul] at H
      rw [hv, norm_zero]
      linarith
    · rw [← he, sub_self, norm_zero, zero_pow (by norm_num), mul_zero] at H
      exact (sub_eq_zero.mp H).symm

/-- **Steepest ascent in a Euclidean coordinate space.**
Let $f:\mathbb R^n\to\mathbb R$ be differentiable at $x$, with $v=\nabla f(x)\ne0$. For
unit directions $u$, the largest derivative at zero of $t\mapsto f(x+tu)$ is $\|v\|$.
The vector $v/\|v\|$ has norm one and its directional derivative is $\|v\|$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3.3, p. 42,
concluding discussion before Definition 8.3.10. -/
theorem isGreatest_unit_lineDeriv {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (hv : ∇ f x ≠ 0) :
    IsGreatest ((lineDeriv ℝ f x) '' {u | ‖u‖ = 1}) ‖∇ f x‖ ∧
    ‖‖∇ f x‖⁻¹ • ∇ f x‖ = 1 ∧ lineDeriv ℝ f x (‖∇ f x‖⁻¹ • ∇ f x) = ‖∇ f x‖ := by
  have hunit : ‖‖∇ f x‖⁻¹ • ∇ f x‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
  have hmax := (lineDeriv_eq_norm_gradient_iff hf hunit).mpr (Or.inr rfl)
  refine ⟨⟨⟨_, hunit, hmax⟩, ?_⟩, hunit, hmax⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [hf.lineDeriv_eq_fderiv, ← inner_gradient_left]
  change ‖u‖ = 1 at hu
  exact (real_inner_le_norm _ _).trans_eq (by rw [hu, mul_one])

end SteepestDirection
