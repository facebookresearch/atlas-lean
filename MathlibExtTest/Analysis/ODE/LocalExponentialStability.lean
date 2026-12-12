/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LocalExponentialStability
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Tests for forward solutions and stability notions on `ℝ`: `3 e^{2t}` solves `x' = 2x`;
`t ↦ t` does not solve `x' = x`; a curve that is a solution only for `t > -1` is still a
forward solution; `x' = 0` is Lyapunov stable at `5` but not locally exponentially stable;
`x' = x` is unstable at `0`, also by the growing-coordinate criterion on `ℝ¹`; `x' = -x` is
locally exponentially stable at `0`, also after the change of coordinates `x ↦ -x`; the
exponential lower bound for `u = e^{2t}` with rate `1`; and `x' = x - 1` is unstable at `1` by the
signed criterion with `σ = -1`. -/

@[expose] public section

open Real Set

namespace MathlibExtTest.Analysis.ODE.LocalExponentialStability

open MathlibExt.Analysis.ODE

/-- **Forward solutions of `x' = 0` are constant.** If `x` is a forward solution of `x' = 0`,
then `x t = x 0` for every `t ≥ 0`.

Source: H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §4.1, Eq. (4.1)
with `f = 0`. -/
theorem const_of_forward_zero {x : ℝ → ℝ} (hx : IsForwardSolution (fun _ => 0) x)
    {t : ℝ} (ht : 0 ≤ t) : x t = x 0 :=
  constant_of_has_deriv_right_zero (fun s hs => (hx s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hx s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩

/-- `t ↦ 3 e^{2t}` is a forward solution of `x' = 2x`. -/
example : IsForwardSolution (fun x : ℝ => 2 * x) (fun t => 3 * exp (2 * t)) := by
  intro t _
  have := (((hasDerivAt_id' t).const_mul 2).exp).const_mul 3
  convert this using 1
  ring

/-- `t ↦ t` is not a forward solution of `x' = x` (at `t = 0` the derivative is `1 ≠ 0`). -/
example : ¬ IsForwardSolution (fun x : ℝ => x) (fun t => t) := by
  intro h
  have := (h 0 le_rfl).unique (hasDerivAt_id 0)
  norm_num at this

/-- Only times `t ≥ 0` matter: a curve equal to `e^t` on `[-1, ∞)` and to `0` before is a
forward solution of `x' = x`. -/
example : IsForwardSolution (fun x : ℝ => x) (fun t => if t < -1 then 0 else exp t) := by
  intro t ht
  have hev : (fun t : ℝ => if t < -1 then 0 else exp t) =ᶠ[nhds t] exp := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < t by linarith)] with s hs
    simp [not_lt.2 (le_of_lt hs)]
  have ht' : ¬ t < -1 := by linarith
  change HasDerivAt _ (if t < -1 then 0 else exp t) t
  simp only [ht', ↓reduceIte]
  exact (hasDerivAt_exp t).congr_of_eventuallyEq hev

/-- `x' = 0` is Lyapunov stable at `5`: every forward solution is constant. -/
example : IsLyapunovStable (fun _ : ℝ => (0 : ℝ)) 5 := by
  intro ε hε
  refine ⟨ε, hε, fun x hx hx0 t ht => ?_⟩
  rw [const_of_forward_zero hx ht]
  exact hx0

/-- `x' = 0` is not locally exponentially stable at `0`: the constant `r/2` does not decay. -/
example : ¬ IsLocallyExponentiallyStable (fun _ : ℝ => (0 : ℝ)) 0 := by
  rintro ⟨r, C, α, hr, hC, hα, h⟩
  have hsol : IsForwardSolution (fun _ : ℝ => (0 : ℝ)) (fun _ => r / 2) :=
    fun t _ => hasDerivAt_const t (r / 2)
  have hb := h _ hsol (by simp [abs_of_pos hr]; linarith) (C / α) (by positivity)
  simp only [sub_zero, Real.norm_eq_abs, abs_of_pos (half_pos hr)] at hb
  have he : C * exp (-(α * (C / α))) < 1 := by
    rw [show α * (C / α) = C by field_simp, exp_neg]
    have := add_one_le_exp C
    rw [mul_inv_lt_iff₀ (exp_pos C)]
    linarith
  nlinarith

/-- `x' = x` is not Lyapunov stable at `0`: `(r/2) e^t` leaves the unit ball. -/
example : ¬ IsLyapunovStable (fun x : ℝ => x) 0 := by
  refine not_isLyapunovStable_of_escape one_pos fun r hr => ?_
  refine ⟨fun t => r / 2 * exp t, fun t _ => ?_, ?_, 2 / r, by positivity, ?_⟩
  · simpa using (hasDerivAt_exp t).const_mul (r / 2)
  · simp [abs_of_pos hr]
    linarith
  · simp only [sub_zero, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    have := add_one_le_exp (2 / r)
    have h2 : r / 2 * (2 / r + 1) ≤ r / 2 * exp (2 / r) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    have h3 : r / 2 * (2 / r + 1) = 1 + r / 2 := by field_simp
    linarith

-- `x' = -x` is locally exponentially stable at `0` with `C = 1`, `α = 1`: every forward
-- solution is `x(0) e^{-t}`.
private theorem isLocallyExponentiallyStable_neg :
    IsLocallyExponentiallyStable (fun x : ℝ => -x) 0 := by
  refine ⟨1, 1, 1, one_pos, one_pos, one_pos, fun x hx _ t ht => ?_⟩
  have hg : ∀ s ∈ Icc (0 : ℝ) t, x s * exp s = x 0 * exp 0 := by
    refine constant_of_has_deriv_right_zero (f := fun s => x s * exp s) ?_ ?_
    · exact fun s hs => ((hx s hs.1).mul (hasDerivAt_exp s)).continuousAt.continuousWithinAt
    · intro s hs
      have := (hx s hs.1).mul (hasDerivAt_exp s)
      have h0 : -x s * exp s + x s * exp s = 0 := by ring
      rw [h0] at this
      exact this.hasDerivWithinAt
  have h := hg t ⟨ht, le_rfl⟩
  rw [exp_zero, mul_one] at h
  have hxt : x t = x 0 * exp (-t) := by
    rw [exp_neg, ← h]
    field_simp
  simp only [sub_zero, Real.norm_eq_abs, hxt, abs_mul, abs_of_pos (exp_pos _), one_mul]
  rw [mul_comm]

-- The change of coordinates `x ↦ -x` carries `x' = -x` to itself, so its local exponential
-- stability transfers through `IsLocallyExponentiallyStable.of_continuousLinearEquiv`.
example : IsLocallyExponentiallyStable (fun x : ℝ => -x) 0 := by
  refine IsLocallyExponentiallyStable.of_continuousLinearEquiv (ContinuousLinearEquiv.neg ℝ) ?_
  simpa using isLocallyExponentiallyStable_neg

/-- Exponential lower bound: `u = e^{2t}` satisfies `u' ≥ u`, hence `e^t ≤ e^{2t}` for `t ≥ 0`. -/
example (t : ℝ) (ht : 0 ≤ t) : exp t ≤ exp (2 * t) := by
  have h := mul_exp_le_of_hasDerivAt (u := fun s => exp (2 * s))
    (u' := fun s => exp (2 * s) * 2) (k := 1)
    (fun s _ => ((hasDerivAt_id' s).const_mul 2).exp.congr_deriv (by ring))
    (by simp) (fun s _ hpos => by
      change 0 < exp (2 * s) at hpos
      linarith) ht
  simpa using h

-- `x' = x` on `ℝ¹` is unstable at `0` by the growing-coordinate criterion: the coordinate grows at
-- rate `1`, and `t ↦ (r / 2) e^t` starts within `r` of `0`.
example : ¬ IsLyapunovStable (fun y : Fin 1 → ℝ => y) 0 := by
  refine not_isLyapunovStable_of_growth (i := 0) (ρ := 1) (c := 1) one_pos one_pos
    (fun y _ _ => by rw [one_mul]) fun r hr => ⟨fun t _ => r / 2 * exp t, fun t _ => ?_, ?_, ?_⟩
  · exact hasDerivAt_pi.2 fun _ => by simpa using ((hasDerivAt_exp t).const_mul (r / 2))
  · simp only [exp_zero, mul_one, sub_zero]
    rw [pi_norm_const, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith
  · simp only [exp_zero, mul_one]
    linarith

-- `x' = x - 1` on `ℝ¹` is unstable at `1` by the signed criterion with `σ = -1`: below `1` the
-- distance to `1` grows at rate `1`, and `t ↦ 1 - (r / 2) e^t` starts within `r` of `1`.
example : ¬ IsLyapunovStable (fun y : Fin 1 → ℝ => y - 1) 1 := by
  refine not_isLyapunovStable_of_signed_growth (i := 0) (σ := -1) (ρ := 1) (c := 1) (by simp)
    one_pos one_pos (fun y _ _ => by simp) fun r hr =>
      ⟨fun t _ => 1 - r / 2 * exp t, fun t _ => ?_, ?_, ?_⟩
  · exact hasDerivAt_pi.2 fun _ => by
      simpa using ((hasDerivAt_exp t).const_mul (r / 2)).const_sub 1
  · rw [pi_norm_lt_iff hr]
    intro i
    simp only [Pi.sub_apply, Pi.one_apply, exp_zero, mul_one, sub_sub_cancel_left, norm_neg,
      Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith
  · simp only [Pi.one_apply, exp_zero, mul_one, sub_sub_cancel_left, neg_mul, one_mul, neg_neg]
    linarith

end MathlibExtTest.Analysis.ODE.LocalExponentialStability
