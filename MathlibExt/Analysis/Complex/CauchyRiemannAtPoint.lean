/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Complex differentiability implies the Cauchy–Riemann equations

If `f : ℂ → ℂ` has complex derivative `f'` at `z₀ = x₀ + i y₀`, the slices `x ↦ f (x + i y₀)` and
`y ↦ f (x₀ + i y)` of real variables have derivatives `f'` at `x₀` and `i f'` at `y₀`, by the chain
rule along the two coordinate lines and `HasDerivAt.comp_ofReal`. So the partial derivatives
`∂f/∂x = f'` and `∂f/∂y = i f'` exist, `∂f/∂x = -i ∂f/∂y`, and with `f = u + i v` this is the
pair `u_x = v_y`, `u_y = -v_x`.

Source: Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in
Complex Analysis*, edition 1.6 (August 2025), §2.3, Theorem 2.3.1(a) and equation (2.3).
-/

namespace MetaMathlibExt

open Complex

@[expose] public section

/-- **Complex differentiability implies the Cauchy–Riemann equations.** Let `f : ℂ → ℂ` have
complex derivative `f'` at `z₀`. Then the partial derivatives of `f` at `z₀` exist: there are
`fx fy : ℂ` such that `x ↦ f (x + z₀.im * I)` has derivative `fx` at `z₀.re` and
`y ↦ f (z₀.re + y * I)` has derivative `fy` at `z₀.im`, as functions of a real variable. They
satisfy the Cauchy–Riemann equation `fx = -I * fy`, the derivative is `f' = fx`, and in real and
imaginary parts `fx.re = fy.im` and `fy.re = -fx.im`, that is, `u_x = v_y` and `u_y = -v_x` for
`f = u + i v`.

Source: Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in
Complex Analysis*, edition 1.6 (August 2025), §2.3, Theorem 2.3.1(a) and equation (2.3). -/
public theorem cauchy_riemann_of_hasDerivAt {f : ℂ → ℂ} {f' z₀ : ℂ} (hf : HasDerivAt f f' z₀) :
    ∃ fx fy : ℂ,
      HasDerivAt (fun x : ℝ => f (x + z₀.im * I)) fx z₀.re ∧
      HasDerivAt (fun y : ℝ => f (z₀.re + y * I)) fy z₀.im ∧
      fx = -I * fy ∧ f' = fx ∧ fx.re = fy.im ∧ fy.re = -fx.im := by
  have hx : HasDerivAt (fun w : ℂ => f (w + z₀.im * I)) f' (z₀.re : ℂ) := by
    have h1 : HasDerivAt (fun w : ℂ => w + z₀.im * I) 1 (z₀.re : ℂ) :=
      (hasDerivAt_id _).add_const _
    have h2 : (z₀.re : ℂ) + z₀.im * I = z₀ := re_add_im z₀
    have := (h2 ▸ hf).comp (z₀.re : ℂ) h1
    rwa [mul_one] at this
  have hy : HasDerivAt (fun w : ℂ => f (z₀.re + w * I)) (f' * I) (z₀.im : ℂ) := by
    have h1 : HasDerivAt (fun w : ℂ => (z₀.re : ℂ) + w * I) I (z₀.im : ℂ) := by
      simpa using ((hasDerivAt_id (z₀.im : ℂ)).mul_const I).const_add (z₀.re : ℂ)
    have h2 : (z₀.re : ℂ) + z₀.im * I = z₀ := re_add_im z₀
    exact (h2 ▸ hf).comp (z₀.im : ℂ) h1
  refine ⟨f', f' * I, hx.comp_ofReal, hy.comp_ofReal, ?_, rfl, ?_, ?_⟩
  · rw [mul_comm f' I, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  · simp
  · simp

end

end MetaMathlibExt
