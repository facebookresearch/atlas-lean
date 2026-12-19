/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
# A finite-horizon counterexample to worst-case disturbance attainment

With no neutral variations, a scalar deterministic trajectory suffices to distinguish the
performance bound from attainment of the maximum in Chen and Ho's evolutionary game.
All payoffs below are the actual integrals on the unit time interval.
-/

@[expose] public section

open MeasureTheory

namespace EvolutionaryGame

/-- For a scalar state `x`, input `v`, state weight `q` and feedback `u = -p x`, the
unit-horizon deterministic gain is `∫ (q x² + (-p x)²) / (x(0)² + ∫ v²)`, both integrals
taken from zero to one. It represents the pathwise ratio in Eq. (8) when the running cost
`t ↦ q * (x t)² + (-p * x t)²` and squared disturbance `t ↦ (v t)²` are interval-integrable
on `[0,1]` and `x(0)² + ∫ v²` is positive. The definition is total: a nonintegrable
integrand has interval integral zero on this interval, and division by zero gives zero.

Sources: B.-S. Chen and S.-J. Ho, doi:10.4137/EBO.S13227, Eq. (8), specialized to the
unit interval, one state coordinate and deterministic paths. -/
noncomputable def scalarFeedbackGain (q p : ℝ) (x v : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, q * (x t) ^ 2 + (-p * x t) ^ 2) /
    (x 0 ^ 2 + ∫ t in (0 : ℝ)..1, (v t) ^ 2)

/-- In the scalar deterministic case `A = -1/2`, `B = 1`, `Q = 1/4`, `P = e = 1/2`,
assume unit initial state, continuous disturbance `v` and a differentiable state `x` satisfying
`x' = -x + v` everywhere. Then its unit-horizon gain under `u = -x/2` is at most `1/2`.
Here the ODE itself gives the storage balance; it is not a hypothesis.

Sources: B.-S. Chen and S.-J. Ho, doi:10.4137/EBO.S13227, Eqs. (7)–(8), (17)–(19);
the unit-horizon scalar specialization is derived here. -/
theorem scalar_gain_le_half {x v : ℝ → ℝ} (hx₀ : x 0 = 1) (hv : Continuous v)
    (hx : ∀ t, HasDerivAt x (-x t + v t) t) : scalarFeedbackGain (1/4) (1/2) x v ≤ 1/2 := by
  have hc : Continuous x := continuous_iff_continuousAt.mpr (fun t => (hx t).continuousAt)
  let cost := fun t => 1/4 * (x t)^2 + (-(1/2) * x t)^2
  let rate := fun t => x t * (-x t + v t)
  have hcost : IntervalIntegrable cost volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp [cost]
    fun_prop
  have hrate : IntervalIntegrable rate volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp [rate]
    fun_prop
  have hftc : (∫ t in (0 : ℝ)..1, rate t) = x 1 ^ 2 / 2 - x 0 ^ 2 / 2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => x t ^ 2 / 2) _ hrate
    intro t _
    convert ((hx t).pow 2).div_const 2 using 1
    dsimp [rate]
    ring
  have hmono : (∫ t in (0 : ℝ)..1, cost t + rate t) ≤ ∫ t in (0 : ℝ)..1, (1/2) * (v t)^2 := by
    apply intervalIntegral.integral_mono_on zero_le_one (hcost.add hrate)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro t _
    dsimp [cost, rate]
    nlinarith [sq_nonneg (x t - v t)]
  rw [intervalIntegral.integral_add hcost hrate, hftc, intervalIntegral.integral_const_mul] at hmono
  have hnon := intervalIntegral.integral_nonneg_of_forall (μ := volume)
    (a := (0 : ℝ)) (b := 1) zero_le_one (fun t => sq_nonneg (v t))
  unfold scalarFeedbackGain
  change (∫ t in (0 : ℝ)..1, cost t) / (x 0 ^ 2 + ∫ t in (0 : ℝ)..1, (v t)^2) ≤ 1/2
  apply (div_le_iff₀ (by rw [hx₀]; linarith : 0 < x 0 ^ 2 + ∫ t in (0 : ℝ)..1, (v t)^2)).mpr
  linarith [sq_nonneg (x 1)]

private theorem unit_quadratic (a b c : ℝ) :
    (∫ t in (0 : ℝ)..1, (a * t ^ 2 + b * t) + c) = a / 3 + b / 2 + c := by
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have hlin : (∫ t in (0 : ℝ)..1, b * t) = b * ∫ t in (0 : ℝ)..1, t :=
    intervalIntegral.integral_const_mul b id
  rw [hlin, intervalIntegral.integral_const_mul, integral_pow, integral_id,
    intervalIntegral.integral_const]
  norm_num
  ring

/-- For `A = -1/2`, `B = 1`, `Q = 1/4`, `P = e = 1/2`, no neutral variations, initial
state one and horizon one, the scalar Riccati residual is zero and `0 < P ≤ e`. Under
`u = -Px` the proposed disturbance `v = B P x/e` has gain `1/4`. The continuous disturbance
`v(t) = (1-t)/2` has gain `7/26 > 1/4`. Both displayed paths solve the same closed-loop ODE
and both disturbances have integrable square on the horizon. The subtractive payoff
`J = ∫ (q x² + (-p x)² - e v²)` is zero on the proposed pair and `1/4` on the alternative.
Thus the proposed disturbance maximizes neither the gain ratio nor the subtractive payoff,
even with equality in the Riccati condition.

Sources: B.-S. Chen and S.-J. Ho, doi:10.4137/EBO.S13227, Eqs. (7)–(8), (13)–(19),
Proposition 1, for the model and objectives; the counterexample is derived here. -/
theorem proposed_disturbance_not_worst_case :
    let a : ℝ := -(1 / 2)
    let b : ℝ := 1
    let q : ℝ := 1 / 4
    let p : ℝ := 1 / 2
    let e : ℝ := 1 / 2
    let J := fun (x v : ℝ → ℝ) =>
      ∫ t in (0 : ℝ)..1, q * (x t) ^ 2 + (-p * x t) ^ 2 - e * (v t) ^ 2
    let x₁ := fun _ : ℝ => (1 : ℝ)
    let v₁ := fun _ : ℝ => (1 : ℝ)
    let x₂ := fun t : ℝ => 1 - t / 2
    let v₂ := fun t : ℝ => (1 - t) / 2
    0 < p ∧ p ≤ e ∧ 2 * a * p - p ^ 2 + p ^ 2 * b ^ 2 / e + q = 0 ∧
      x₁ 0 = 1 ∧ x₂ 0 = 1 ∧ (∀ t, v₁ t = b * p * x₁ t / e) ∧
      (∀ t, HasDerivAt x₁ (a * x₁ t - p * x₁ t + b * v₁ t) t) ∧
      (∀ t, HasDerivAt x₂ (a * x₂ t - p * x₂ t + b * v₂ t) t) ∧
      IntervalIntegrable (fun t => (v₁ t) ^ 2) volume 0 1 ∧
      IntervalIntegrable (fun t => (v₂ t) ^ 2) volume 0 1 ∧
      scalarFeedbackGain q p x₁ v₁ = 1 / 4 ∧ scalarFeedbackGain q p x₂ v₂ = 7 / 26 ∧
      scalarFeedbackGain q p x₁ v₁ < scalarFeedbackGain q p x₂ v₂ ∧
      J x₁ v₁ = 0 ∧ J x₂ v₂ = 1 / 4 ∧ J x₁ v₁ < J x₂ v₂ := by
  dsimp only
  have h₁ : scalarFeedbackGain (1/4) (1/2) (fun _ => 1) (fun _ => 1) = 1/4 := by
    norm_num [scalarFeedbackGain, intervalIntegral.integral_const]
  have h₂ : scalarFeedbackGain (1/4) (1/2) (fun t => 1 - t/2) (fun t => (1-t)/2) = 7/26 := by
    have hn (t : ℝ) : 1/4 * (1-t/2)^2 + (-(1/2)*(1-t/2))^2 =
        ((1/8)*t^2 + (-(1/2))*t) + 1/2 := by ring
    have hd (t : ℝ) : ((1-t)/2)^2 = ((1/4)*t^2 + (-(1/2))*t) + 1/4 := by ring
    simp only [scalarFeedbackGain, hn, hd, unit_quadratic]
    norm_num
  have hJ₁ : (∫ _t in (0 : ℝ)..1, (1 / 4 : ℝ) * 1 ^ 2 + (-(1 / 2) * 1) ^ 2 -
      (1 / 2) * 1 ^ 2) = 0 := by norm_num
  have hJ₂ : (∫ t in (0 : ℝ)..1, 1 / 4 * (1 - t / 2) ^ 2 + (-(1 / 2) * (1 - t / 2)) ^ 2 -
      (1 / 2) * ((1 - t) / 2) ^ 2) = 1 / 4 := by
    have h (t : ℝ) : 1 / 4 * (1 - t / 2) ^ 2 + (-(1 / 2) * (1 - t / 2)) ^ 2 -
        (1 / 2) * ((1 - t) / 2) ^ 2 = (0 * t ^ 2 + (-(1 / 4)) * t) + 3 / 8 := by ring
    simp only [h, unit_quadratic]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, rfl, by norm_num, fun _ => by norm_num,
    fun t => ?_, fun t => ?_, ?_, ?_, h₁, h₂, ?_, hJ₁, hJ₂, ?_⟩
  · convert hasDerivAt_const t (1 : ℝ) using 1
    norm_num
  · have h : HasDerivAt (fun s : ℝ => 1 - s / 2) (-(1 / 2)) t :=
      ((hasDerivAt_id t).div_const 2).const_sub 1
    convert h using 1
    ring
  · apply Continuous.intervalIntegrable
    fun_prop
  · apply Continuous.intervalIntegrable
    fun_prop
  · rw [h₁, h₂]
    norm_num
  · rw [hJ₁, hJ₂]
    norm_num

end EvolutionaryGame
