/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.Analysis.Integration.LeibnizRectangle

/-!
# Exponential moments on the unit interval

Differentiating the exponential integral with respect to its parameter gives a recurrence for
all polynomially weighted moments and an explicit finite sum at parameter one.
-/

public section

open Set Real

namespace ExponentialIntervalMoments

private noncomputable abbrev M (n : ℕ) (t : ℝ) := ∫ x in (0 : ℝ)..1, x ^ n * exp (t * x)

private theorem base_identity (t : ℝ) : t * M 0 t = exp t - 1 := by
  simp [M]

/-- **Differentiation raises the degree of an exponential moment.**
For each nonnegative integer $n$ the function $t\mapsto\int_0^1x^ne^{tx}\,dx$ is differentiable
at every real $t$ with derivative $\int_0^1x^{n+1}e^{tx}\,dx$, including at $t=0$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.1, Theorem 9.1.1,
pp. 65–66, gives differentiation under the integral. Exercise 9.1.4, p. 68, asks to use it to
compute the moments at parameter one. The displayed parameter family is derived here. -/
theorem hasDerivAt_moment (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x in (0 : ℝ)..1, x ^ n * exp (s * x))
      (∫ x in (0 : ℝ)..1, x ^ (n + 1) * exp (t * x)) t := by
  let f := fun x s : ℝ => x ^ n * exp (s * x)
  let g := fun x s : ℝ => x ^ (n + 1) * exp (s * x)
  have h₁ : Continuous f.uncurry := by unfold f Function.uncurry; fun_prop
  have h₂ : Continuous g.uncurry := by unfold g Function.uncurry; fun_prop
  have hD (x s : ℝ) : HasDerivAt (f x) (g x s) s := by
    have H := (((hasDerivAt_id' s).mul_const x).exp).const_mul (x ^ n)
    convert H using 1; dsimp [g]; ring
  have hl : t - 1 < t := by linarith
  have hr : t < t + 1 := by linarith
  exact (intervalIntegral.hasDerivWithinAt_integral_on_rectangle (f := f) (p := g) zero_le_one
    h₁.continuousOn h₂.continuousOn (fun x _ s _ => (hD x s).hasDerivWithinAt)
    (show t ∈ Icc (t - 1) (t + 1) from ⟨hl.le, hr.le⟩)).hasDerivAt (Icc_mem_nhds hl hr)

/-- **Recurrence for moments of a parameter-dependent exponential.**
Write $M_n(t)=\int_0^1 x^n e^{tx}\,dx$. For every real $t$ and nonnegative integer $n$,
$tM_{n+1}(t)+(n+1)M_n(t)=e^t$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§9.1, Exercise 9.1.4, p. 68, for evaluation at $t=1$ by differentiating under the integral.
The recurrence at all real parameters, without division at zero, is derived here. -/
theorem moment_recurrence (n : ℕ) (t : ℝ) :
    t * (∫ x in (0 : ℝ)..1, x ^ (n + 1) * exp (t * x)) +
      (n + 1 : ℝ) * (∫ x in (0 : ℝ)..1, x ^ n * exp (t * x)) = exp t := by
  change t * M (n+1) t + (n+1 : ℝ) * M n t = exp t
  induction n generalizing t with
  | zero =>
    have H := (hasDerivAt_id' t).fun_mul (hasDerivAt_moment 0 t)
    have h := H.unique (((hasDerivAt_exp t).sub_const 1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall base_identity))
    change 1 * M 0 t + t * M 1 t = exp t at h
    simp only [Nat.cast_zero, zero_add, one_mul]; linarith
  | succ n ih =>
    have H := ((hasDerivAt_id' t).fun_mul (hasDerivAt_moment (n + 1) t)).add
      ((hasDerivAt_moment n t).const_mul (n + 1 : ℝ))
    have h := H.unique ((hasDerivAt_exp t).congr_of_eventuallyEq (Filter.Eventually.of_forall ih))
    change 1 * M (n+1) t + t * M (n+2) t + (n+1 : ℝ) * M (n+1) t = exp t at h
    push_cast; linarith

/-- **A finite sum for exponential moments of monomials.**
For every integer $n\geq0$, the integral $\int_0^1x^n e^x\,dx$ equals
$(-1)^n n!\bigl(e\sum_{j=0}^n(-1)^j/j!-1\bigr)$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§9.1, Exercise 9.1.4, p. 68. The exercise prescribes parameter differentiation rather than
integration by parts; the explicit finite sum is derived here. -/
theorem moment_one_eq_sum (n : ℕ) : (∫ x in (0 : ℝ)..1, x ^ n * exp x) =
    (-1 : ℝ) ^ n * n.factorial * (exp 1 * ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j / j.factorial
      - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := moment_recurrence n 1
    simp only [one_mul] at h
    rw [ih] at h
    rw [Finset.sum_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    have hs : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    have H : (n : ℝ) + 1 ≠ 0 := by positivity
    have hsign := congrArg (fun y : ℝ => exp 1 * y) hs
    field_simp [Nat.factorial_succ, hn, H]
    nlinarith only [h, hsign]

end ExponentialIntervalMoments
