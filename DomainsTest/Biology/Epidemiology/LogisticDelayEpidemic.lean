/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.LogisticDelayEpidemic
public import Domains.Biology.Dynamics.Logistic
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Tests for the logistic delay epidemic equation

Non-vacuity witnesses for the three solution predicates (the endemic equilibria, a decaying
exponential solving the linear equation, a forced linear solution); the scaling of Section 3
and the deviation equation on the equilibrium; the characteristic function at `0`, a real
characteristic root, and the hypotheses of the root and decay statements for `β = 2`, `γ = 1`,
`τ = 3 / 2` (so `β̃ = 3`, `β* = 2 / 3`, `b = 2`, `ρ = 1 / 2`, `c = 1`, `B = e² > 1`); and the
upper bound of the well-posedness statement as the logistic solution with rate `β̃`, carrying
capacity `1 / β*` and initial value `f₀`.
-/

@[expose] public section

open Real Set Filter
open scoped Topology
open Domains.Biology.Epidemiology.LogisticDelayEpidemic

namespace DomainsTest.Biology.Epidemiology.LogisticDelayEpidemic

/-! ### Non-vacuity witnesses -/

/-- The endemic equilibrium `F = β / (β + γ) = 2 / 3` solves the unscaled equation for
`β = 2`, `γ = 1`, `τ = 3 / 2`. -/
example : IsSolution 2 1 (3 / 2) (fun _ => 2 / 3) (fun _ => 2 / 3) := by
  have := isSolution_const (β := 2) (γ := 1) (τ := 3 / 2) (by norm_num)
  norm_num at this ⊢
  exact this

/-- The equilibrium `f = 1` solves the scaled equation for `β = 2`, `γ = 1`, `τ = 3 / 2`. -/
example : IsScaledSolution 2 1 (3 / 2) (fun _ => 1) (fun _ => 1) :=
  isScaledSolution_one (by norm_num)

/-- A nonconstant witness for the linear equation: with `b = 1 / 2` and `c = 1 / (2 e)`,
`ε(t) = e^{-t}` solves `ε'(t) + b ε(t) + c ε(t - 1) = 0` with history `e^{-t}`. -/
theorem isLinearSolution_exp_neg :
    IsLinearSolution (1 / 2) (1 / (2 * exp 1)) 0 (fun t => exp (-t)) (fun t => exp (-t)) where
  eqOn_history _ _ := rfl
  continuousOn := by fun_prop
  hasDerivWithinAt t _ := by
    convert ((hasDerivAt_neg t).exp).hasDerivWithinAt using 1
    have h : exp (-(t - 1)) = exp (-t) * exp 1 := by rw [← exp_add]; ring_nf
    rw [Pi.zero_apply, h]
    field_simp
    ring

/-- A forced witness: `ε(t) = t` solves `ε'(t) + b ε(t) + c ε(t - 1) = v(t)` with
`v(t) = 1 + b t + c (t - 1)`, for every `b` and `c`. -/
example (b c : ℝ) :
    IsLinearSolution b c (fun t => 1 + b * t + c * (t - 1)) (fun t => t) (fun t => t) where
  eqOn_history _ _ := rfl
  continuousOn := continuousOn_id
  hasDerivWithinAt t _ := by
    convert (hasDerivAt_id' t).hasDerivWithinAt using 1
    ring

/-! ### Scaling and the deviation equation -/

/-- The scaling `f(t) = F(τ t) / F_∞` sends the unscaled equilibrium `F_∞ = 2 / 3` to the scaled
equilibrium `1`. -/
example : IsScaledSolution 2 1 (3 / 2) (fun _ => 1) (fun _ => 1) := by
  have h := (isSolution_const (β := 2) (γ := 1) (τ := 3 / 2) (by norm_num)).isScaledSolution
    (by norm_num) (by norm_num) (by norm_num)
  convert h using 2 <;> norm_num

/-- Scaling back sends the scaled equilibrium `1` to the unscaled equilibrium `F_∞ = 2 / 3`. -/
example : IsSolution 2 1 (3 / 2) (fun _ => 2 / 3) (fun _ => 2 / 3) := by
  have h := (isScaledSolution_one (β := 2) (γ := 1) (τ := 3 / 2) (by norm_num)).isSolution
    (by norm_num) (by norm_num) (by norm_num)
  convert h using 2 <;> norm_num

/-- On the equilibrium `f = 1` the deviation `f - 1 = 0` solves the linear equation with zero
forcing and zero history; here `b = β̃ β* = 2` and `c = β̃ γ* = 1`. -/
example : IsLinearSolution 2 1 0 0 0 := by
  have h := (isScaledSolution_one (β := 2) (γ := 1) (τ := 3 / 2)
    (by norm_num)).isLinearSolution_deviation (by norm_num)
  have hb : (2 : ℝ) * (3 / 2) * (2 / (2 + 1)) = 2 := by norm_num
  have hc : (2 : ℝ) * (3 / 2) * (1 / (2 + 1)) = 1 := by norm_num
  rw [hb, hc] at h
  convert h using 1 <;> funext t <;> simp

/-! ### The characteristic function -/

/-- `h(0) = b (1 + ρ) = b + c`. -/
example (b ρ : ℝ) : charFun b ρ 0 = b * (1 + ρ) := by simp [charFun]

/-- A real root: for `b = 1 / 2` and `ρ = 1 / e` (so `c = 1 / (2 e)` and `B = e^{-1/2} / 2`, below
`e^{-1}`), `h(-1) = 0`; it matches the solution `e^{-t}` of `isLinearSolution_exp_neg`. -/
theorem charFun_neg_one : charFun (1 / 2) (exp 1)⁻¹ (-1) = 0 := by
  rw [charFun, neg_neg]
  push_cast
  rw [inv_mul_cancel₀ (Complex.exp_ne_zero 1)]
  norm_num

/-- The same root through the exponential solution: `t ↦ e^{-t}` solves the linear homogeneous
equation with `b = 1 / 2` and `c = ρ b = 1 / (2 e)`. -/
example : ∀ t : ℝ, HasDerivAt (fun u : ℝ => Complex.exp ((-1 : ℂ) * u))
    (-((1 / 2 : ℝ) * Complex.exp ((-1 : ℂ) * t) +
      (exp 1)⁻¹ * (1 / 2 : ℝ) * Complex.exp ((-1 : ℂ) * ↑(t - 1)))) t :=
  hasDerivAt_cexp_iff_charFun_eq_zero.2 charFun_neg_one

/-- The real-part equation (6.2) at the root `-1`: `x + b + c e^{-x} cos y = 0`. -/
example : (-1 : ℂ).re + 1 / 2 + (exp 1)⁻¹ * (1 / 2) * exp (-(-1 : ℂ).re) * cos (-1 : ℂ).im = 0 :=
  (charFun_eq_zero_iff.1 charFun_neg_one).1

/-! ### Hypotheses of the root and decay statements: `β = 2`, `γ = 1`, `τ = 3 / 2` -/

/-- The derived constants: `b = β̃ β* = (2 · 3/2) · 2/(2 + 1) = 2`, `ρ = γ / β = 1 / 2`, and
`c = ρ b = 1`, which is also `β̃ γ* = (2 · 3/2) · 1/(2 + 1)`. -/
example : (2 : ℝ) * (3 / 2) * (2 / (2 + 1)) = 2 ∧ (1 : ℝ) / 2 * 2 = 1 ∧
    (2 : ℝ) * (3 / 2) * (1 / (2 + 1)) = 1 := by norm_num

/-- Sauer's standing assumption (6.5) holds: `B = ρ b e^b = e² > 1`. -/
example : 1 < (1 / 2 : ℝ) * 2 * exp 2 := by
  have := add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
  linarith

/-- `c = 1 < π`. -/
example : (1 / 2 : ℝ) * 2 < π := by linarith [pi_gt_three]

/-- Every zero of `h` has negative real part (`c = 1 < b = 2`), so `x₀ < 0`. -/
example : ∀ s, charFun 2 (1 / 2) s = 0 → s.re < 0 := fun _ hs =>
  re_neg_of_charFun_eq_zero (by norm_num) (by norm_num) (by norm_num) hs

/-- The zeros of `h` are simple: `ρ b e^{b + 1} = e³ ≠ 1`. -/
example : ∀ s, charFun 2 (1 / 2) s = 0 → deriv (charFun 2 (1 / 2)) s ≠ 0 := by
  refine fun _ hs => deriv_charFun_ne_zero ?_ hs
  have h3 : (1 : ℝ) < exp (2 + 1) := by
    have := add_one_lt_exp (by norm_num : (2 + 1 : ℝ) ≠ 0)
    linarith
  rw [show (1 / 2 : ℝ) * 2 * exp (2 + 1) = exp (2 + 1) by ring]
  exact h3.ne'

/-- The forcing `v` of the nonlinear statement converges on the equilibrium `f = 1`, where it
vanishes. -/
example : Tendsto (fun t : ℝ => -((fun _ => (1 : ℝ)) t - 1) *
    (2 * ((fun _ => (1 : ℝ)) t - 1) + 1 * ((fun _ => (1 : ℝ)) (t - 1) - 1))) atTop (𝓝 0) := by
  simp

/-! ### The upper bound is the logistic solution -/

/-- The upper bound `f₀ / (β* f₀ + (1 - β* f₀) e^{-β̃ t})` of the well-posedness statement is the
logistic solution with rate `β̃`, carrying capacity `1 / β*` and initial value `f₀`
(`β̃ t ≥ 0`, `β* > 0`, `f₀ > 0`). -/
example {βt βs f₀ t : ℝ} (hβt : 0 ≤ βt * t) (hβs : 0 < βs) (hf₀ : 0 < f₀) :
    f₀ / (βs * f₀ + (1 - βs * f₀) * exp (-(βt * t))) =
      MathlibExt.Biology.Dynamics.Logistic.logistic βt βs⁻¹ f₀ t := by
  have hden := MathlibExt.Biology.Dynamics.Logistic.logistic_denom_pos (inv_pos.2 hβs) hf₀
    (Or.inl hβt)
  have he : exp (-(βt * t)) = (exp (βt * t))⁻¹ := exp_neg _
  have hpos : 0 < exp (βt * t) := exp_pos _
  have hden' : 0 < βs * f₀ + (1 - βs * f₀) * exp (-(βt * t)) := by
    rw [he]
    have : βs * f₀ + (1 - βs * f₀) * (exp (βt * t))⁻¹ =
        βs * (exp (βt * t))⁻¹ * (βs⁻¹ + f₀ * (exp (βt * t) - 1)) := by
      field_simp
      ring
    rw [this]
    positivity
  rw [MathlibExt.Biology.Dynamics.Logistic.logistic, he]
  rw [he] at hden'
  field_simp
  ring

end DomainsTest.Biology.Epidemiology.LogisticDelayEpidemic
