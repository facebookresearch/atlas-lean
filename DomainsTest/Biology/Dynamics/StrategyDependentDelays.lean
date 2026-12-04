/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.StrategyDependentDelays
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

/-! Tests for replicator dynamics with strategy-dependent time delays: a non-vacuity witness, the
explicit solution on the first step of the method of steps, well-posedness with a vanishing
delay, exact stationary solutions with positive and negative growth rates, stag-hunt stationary
frequencies for parameters where the principal Lambert value is `1`, and contrasts in which a
hypothesis of the main results fails. -/

open Set Real Filter Topology

namespace DomainsTest.Biology.Dynamics.StrategyDependentDelays

open Domains.Biology.Dynamics.StrategyDependentDelays
open MetaMathlibExt (lambertW lambertW_mul_exp_self)

-- On `[t₀, t₁]`, a function with right derivative `-u + k` is `k + (u(t₀) - k) e^{-(t - t₀)}`.
theorem eq_of_hasDerivWithinAt_neg_add {u : ℝ → ℝ} {k t₀ t₁ : ℝ}
    (hu : ContinuousOn u (Icc t₀ t₁))
    (hd : ∀ t ∈ Ico t₀ t₁, HasDerivWithinAt u (-u t + k) (Ici t) t) {t : ℝ}
    (ht : t ∈ Icc t₀ t₁) : u t = k + (u t₀ - k) * exp (-(t - t₀)) := by
  have hg : ContinuousOn (fun s => (u s - k) * exp (s - t₀)) (Icc t₀ t₁) :=
    (hu.sub continuousOn_const).mul (by fun_prop)
  have hgd : ∀ s ∈ Ico t₀ t₁,
      HasDerivWithinAt (fun s => (u s - k) * exp (s - t₀)) 0 (Ici s) s := by
    intro s hs
    have h1 := ((hd s hs).sub_const k).mul (((hasDerivAt_id s).sub_const t₀).exp.hasDerivWithinAt)
    convert h1 using 1
    · funext x
      simp
    · simp only [id_eq]
      ring
  have h := constant_of_has_deriv_right_zero hg hgd t ht
  simp only [sub_self, exp_zero, mul_one] at h
  have hE : exp (t - t₀) * exp (-(t - t₀)) = 1 := by rw [← exp_add]; simp
  linear_combination exp (-(t - t₀)) * h - (u t - k) * hE

/-! ### A non-vacuity witness -/

/-- **Non-vacuity witness.** With all payoffs `1` and delays `1` and `2`, the constant frequency
`1/2` and population `1` solve the system: `F(1/2) = 0` with growth rate `0`. -/
theorem isSolution_const :
    IsSolution 1 1 1 1 1 2 (fun _ => 1 / 2) (fun _ => 1) (fun _ => 1 / 2) (fun _ => 1) := by
  have hU : payoff 1 1 (1 / 2) = 1 := by unfold payoff; norm_num
  have hγ : growthRate 1 1 1 1 1 2 (1 / 2) = 0 := by simp [growthRate]
  have hF : stationaryFunction 1 1 1 1 1 2 (1 / 2) = 0 := by
    rw [stationaryFunction_eq (by norm_num) (by rw [hU]; norm_num) (by rw [hU]; norm_num), hγ, hU]
    simp
  have := isSolution_stationary (p₀ := 1) (by norm_num) (by rw [hU]; norm_num)
    (by rw [hU]; norm_num) hF one_ne_zero
  rw [hγ] at this
  simpa using this

/-! ### The first step of the method of steps -/

/-- **The first step.** For the payoffs `a = 2`, `b = c = d = 1`, the delays `τ_C = τ_D = 1` and
the history `x = 1/2`, `p = 1`, every solution has `p(t) = 5/4 - e^{-t}/4` and
`x(t) = (3 - e^{-t}) / (5 - e^{-t})` for `t ∈ [0, 1]`. -/
theorem first_step {x p : ℝ → ℝ}
    (h : IsSolution 2 1 1 1 1 1 (fun _ => 1 / 2) (fun _ => 1) x p) {t : ℝ} (ht : t ∈ Icc 0 1) :
    p t = 5 / 4 - exp (-t) / 4 ∧ x t = (3 - exp (-t)) / (5 - exp (-t)) := by
  have hhist : ∀ s ∈ Icc (0 : ℝ) 1, x (s - 1) = 1 / 2 ∧ p (s - 1) = 1 := fun s hs =>
    ⟨h.eqOn_freq ⟨by simp; linarith [hs.1], by linarith [hs.2]⟩,
      h.eqOn_size ⟨by simp; linarith [hs.1], by linarith [hs.2]⟩⟩
  have h0 : x 0 = 1 / 2 ∧ p 0 = 1 :=
    ⟨h.eqOn_freq ⟨by norm_num, le_rfl⟩, h.eqOn_size ⟨by norm_num, le_rfl⟩⟩
  have hpc : ContinuousOn p (Icc 0 1) := h.continuousOn_size.mono fun s hs => by
    simp only [mem_Ici]; linarith [hs.1, le_max_left (1 : ℝ) 1]
  have hxc : ContinuousOn x (Icc 0 1) := h.continuousOn_freq.mono fun s hs => by
    simp only [mem_Ici]; linarith [hs.1, le_max_left (1 : ℝ) 1]
  have hp := eq_of_hasDerivWithinAt_neg_add (k := 5 / 4) hpc (fun s hs => by
    have := h.hasDerivWithinAt_size s hs.1
    rw [(hhist s ⟨hs.1, hs.2.le⟩).1, (hhist s ⟨hs.1, hs.2.le⟩).2] at this
    convert this using 1
    unfold payoff
    ring) ht
  have hC := eq_of_hasDerivWithinAt_neg_add (u := fun s => x s * p s) (k := 3 / 4)
    (hxc.mul hpc) (fun s hs => by
      have := h.hasDerivWithinAt_popC hs.1
      rw [(hhist s ⟨hs.1, hs.2.le⟩).1, (hhist s ⟨hs.1, hs.2.le⟩).2] at this
      convert this using 1
      unfold payoff
      ring) ht
  simp only [h0.1, h0.2, sub_zero] at hp hC
  have hE : exp (-t) ≤ 1 := exp_le_one_iff.2 (by linarith [ht.1])
  have hpt : p t = 5 / 4 - exp (-t) / 4 := by rw [hp]; ring
  refine ⟨hpt, ?_⟩
  have hp0 : p t ≠ 0 := by rw [hpt]; linarith
  have h5 : 5 - exp (-t) ≠ 0 := by linarith
  rw [eq_div_iff h5]
  have hx : x t = (3 / 4 - exp (-t) / 4) / p t := by
    rw [eq_div_iff hp0]; linarith
  rw [hx, hpt]
  field_simp

/-- Well-posedness gives the solution of the first step; at `t = 1` its frequency is
`(3 - e⁻¹) / (5 - e⁻¹)`. -/
example : ∃ x p, IsSolution 2 1 1 1 1 1 (fun _ => 1 / 2) (fun _ => 1) x p ∧
    x 1 = (3 - exp (-1)) / (5 - exp (-1)) := by
  obtain ⟨x, p, h, -, -⟩ := wellPosed (a := 2) (b := 1) (c := 1) (d := 1) (τC := 1) (τD := 1)
    (φx := fun _ => 1 / 2) (φp := fun _ => 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) continuousOn_const continuousOn_const
    (fun _ _ => ⟨by norm_num, by norm_num⟩) (fun _ _ => zero_le_one) one_pos
  exact ⟨x, p, h, (first_step h ⟨zero_le_one, le_rfl⟩).2⟩

/-- Well-posedness with a vanishing delay `τ_C = 0`, where the birth term of `C` is current. -/
example : ∃ x p, IsSolution 2 1 1 1 0 1 (fun _ => 1 / 2) (fun _ => 1) x p ∧
    ∀ t, 0 ≤ t → x t ∈ Icc 0 1 ∧ 0 < p t := by
  obtain ⟨x, p, h, hpos, -⟩ := wellPosed (a := 2) (b := 1) (c := 1) (d := 1) (τC := 0) (τD := 1)
    (φx := fun _ => 1 / 2) (φp := fun _ => 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) le_rfl (by norm_num) continuousOn_const continuousOn_const
    (fun _ _ => ⟨by norm_num, by norm_num⟩) (fun _ _ => zero_le_one) one_pos
  exact ⟨x, p, h, hpos⟩

/-! ### Exact stationary solutions -/

theorem payoff_three : payoff (3 * exp 1) (exp 1) (1 / 2) = 2 * exp 1 := by
  unfold payoff; ring

theorem payoff_one_three : payoff 1 3 (1 / 2) = 2 := by unfold payoff; norm_num

theorem growthRate_three : growthRate (3 * exp 1) (exp 1) 1 3 1 0 (1 / 2) = 1 := by
  rw [growthRate, payoff_three, payoff_one_three, mul_div_cancel_left₀ _ two_ne_zero, log_exp]
  norm_num

/-- **A stationary solution with growth rate `1`.** For the payoffs `a = 3e`, `b = e`, `c = 1`,
`d = 3` and the delays `(τ_C, τ_D) = (1, 0)`, `x ≡ 1/2` and `p(t) = e^t` solve the system. -/
theorem isSolution_three :
    IsSolution (3 * exp 1) (exp 1) 1 3 1 0 (fun _ => 1 / 2) (fun t => exp t) (fun _ => 1 / 2)
      (fun t => exp t) := by
  have := isSolution_stationary (p₀ := 1) one_ne_zero (by rw [payoff_three]; positivity)
    (by rw [payoff_one_three]; norm_num) stationaryFunction_examples.1 one_ne_zero
  rw [growthRate_three] at this
  simpa using this

example : IsStationaryFrequency (3 * exp 1) (exp 1) 1 3 1 0 (1 / 2) :=
  ⟨_, _, _, _, isSolution_three, fun _ _ => rfl⟩

/-- The population of that solution grows: `λ(1/2) = 1 > 0`. -/
example : Tendsto (fun t => |exp t|) atTop atTop :=
  (isSolution_three.stationary zero_le_one le_rfl one_ne_zero ⟨by norm_num, by norm_num⟩
    (by rw [payoff_three]; positivity) (by rw [payoff_one_three]; norm_num)
    (fun _ _ => rfl)).2.2.1 (by rw [growthRate_three]; norm_num)

theorem payoff_dying_C :
    payoff (3 / 4 * exp (-(1 / 2))) (1 / 4 * exp (-(1 / 2))) (1 / 2) = exp (-(1 / 2)) / 2 := by
  unfold payoff; ring

theorem payoff_dying_D : payoff (1 / 4) (3 / 4) (1 / 2) = 1 / 2 := by unfold payoff; norm_num

theorem growthRate_dying :
    growthRate (3 / 4 * exp (-(1 / 2))) (1 / 4 * exp (-(1 / 2))) (1 / 4) (3 / 4) 1 0 (1 / 2) =
      -(1 / 2) := by
  rw [growthRate, payoff_dying_C, payoff_dying_D,
    show exp (-(1 / 2)) / 2 / (1 / 2) = exp (-(1 / 2)) by ring, log_exp]
  norm_num

/-- **A stationary solution with growth rate `-1/2`.** For the payoffs `a = 3 e^{-1/2} / 4`,
`b = e^{-1/2} / 4`, `c = 1/4`, `d = 3/4` and the delays `(1, 0)`, `x ≡ 1/2` and `p(t) = e^{-t/2}`
solve the system, and the population dies out. -/
theorem isSolution_dying :
    IsSolution (3 / 4 * exp (-(1 / 2))) (1 / 4 * exp (-(1 / 2))) (1 / 4) (3 / 4) 1 0
      (fun _ => 1 / 2) (fun t => exp (-(1 / 2) * t)) (fun _ => 1 / 2)
      (fun t => exp (-(1 / 2) * t)) := by
  have hC : 0 < payoff (3 / 4 * exp (-(1 / 2))) (1 / 4 * exp (-(1 / 2))) (1 / 2) := by
    rw [payoff_dying_C]; positivity
  have hD : 0 < payoff (1 / 4) (3 / 4) (1 / 2) := by rw [payoff_dying_D]; norm_num
  have hF : stationaryFunction (3 / 4 * exp (-(1 / 2))) (1 / 4 * exp (-(1 / 2))) (1 / 4) (3 / 4)
      1 0 (1 / 2) = 0 := by
    rw [stationaryFunction_eq one_ne_zero hC hD, growthRate_dying, payoff_dying_D]
    norm_num
  have := isSolution_stationary (p₀ := 1) one_ne_zero hC hD hF one_ne_zero
  rw [growthRate_dying] at this
  simpa using this

example : Tendsto (fun t => exp (-(1 / 2) * t)) atTop (𝓝 0) :=
  (isSolution_dying.stationary zero_le_one le_rfl one_ne_zero ⟨by norm_num, by norm_num⟩
    (by rw [payoff_dying_C]; positivity) (by rw [payoff_dying_D]; norm_num)
    (fun _ _ => rfl)).2.2.2 (by rw [growthRate_dying]; norm_num)

/-! ### The stag hunt -/

/-- For `a = 2`, `β = 1/2`, `τ_C = 2`, `τ_D = 1` the Lambert value is `W_p(e) = 1`, and the
stag-hunt frequency is `1/2`: the only positive zero of `F`, and a stationary frequency. -/
example : lambertW (1 * (1 / 2) * 2 * exp 1) = 1 ∧
    stagHuntFrequency 2 (1 / 2) 2 1 (lambertW (1 * (1 / 2) * 2 * exp 1)) = 1 / 2 ∧
    stationaryFunction 2 0 (1 / 2 * 2) (1 / 2 * 2) 2 1 (1 / 2) = 0 ∧
    (∀ y, 0 < y → stationaryFunction 2 0 (1 / 2 * 2) (1 / 2 * 2) 2 1 y = 0 → y = 1 / 2) ∧
    IsStationaryFrequency 2 0 (1 / 2 * 2) (1 / 2 * 2) 2 1 (1 / 2) := by
  have hW : lambertW (1 * (1 / 2) * 2 * exp 1) = 1 := by
    rw [show (1 : ℝ) * (1 / 2) * 2 * exp 1 = 1 * exp 1 by ring]
    exact lambertW_mul_exp_self (by norm_num)
  have hx : stagHuntFrequency 2 (1 / 2) 2 1 1 = 1 / 2 := by
    rw [stagHuntFrequency]
    norm_num
  obtain ⟨-, hF, huniq, hstat⟩ :=
    stagHunt_stationaryFrequency (a := 2) (β := 1 / 2) (τC := 2) (τD := 1) (by norm_num)
      (by norm_num) (by norm_num) one_pos (by norm_num)
  rw [hW, hx] at hF huniq hstat
  exact ⟨hW, by rw [hW, hx], hF, huniq, hstat (by norm_num)⟩

/-- For `a = 2 / e`, `β = 1/4`, `τ_C = 0`, `τ_D = 2` the Lambert value is again
`W_p(2 · (1/4) · (2/e) · e²) = W_p(e) = 1`, the stag-hunt frequency is `e / 4 ∈ (0, 1)`, an interior
stationary frequency, and its growth rate is `-1/2 < 0`, as `a < 1` requires. -/
example : stagHuntFrequency (2 / exp 1) (1 / 4) 0 2 (lambertW (2 * (1 / 4) * (2 / exp 1) * exp 2)) =
      exp 1 / 4 ∧
    IsStationaryFrequency (2 / exp 1) 0 (1 / 4 * (2 / exp 1)) (1 / 4 * (2 / exp 1)) 0 2
      (exp 1 / 4) ∧
    growthRate (2 / exp 1) 0 (1 / 4 * (2 / exp 1)) (1 / 4 * (2 / exp 1)) 0 2 (exp 1 / 4) =
      -(1 / 2) := by
  have he := exp_pos 1
  have hW : lambertW (2 * (1 / 4) * (2 / exp 1) * exp 2) = 1 := by
    have h2 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    rw [show 2 * (1 / 4) * (2 / exp 1) * exp 2 = 1 * exp 1 by rw [h2]; field_simp; ring]
    exact lambertW_mul_exp_self (by norm_num)
  have hx : stagHuntFrequency (2 / exp 1) (1 / 4) 0 2 1 = exp 1 / 4 := by
    rw [stagHuntFrequency, show (0 : ℝ) / (0 - 2) = 0 by norm_num, Real.rpow_zero,
      show ((0 : ℝ) - 2) / 2 = -1 by norm_num, Real.rpow_neg_one]
    field_simp
    ring
  obtain ⟨-, -, -, hstat⟩ :=
    stagHunt_stationaryFrequency (a := 2 / exp 1) (β := 1 / 4) (τC := 0) (τD := 2)
      (by positivity) (by norm_num) le_rfl two_pos (by norm_num)
  rw [hW, hx] at hstat
  refine ⟨by rw [hW, hx], hstat (by linarith [exp_one_lt_d9]), ?_⟩
  rw [growthRate, payoff_stagHunt_C, payoff_stagHunt_D,
    show 2 / exp 1 * (exp 1 / 4) / (1 / 4 * (2 / exp 1)) = exp 1 by field_simp, log_exp]
  norm_num

/-! ### Contrasts -/

/-- **`φ_p(0) > 0` cannot be dropped.** With `φ_p ≡ 0` there is no solution: the frequency
equation divides by `p(0) = 0`. -/
example : ¬ ∃ x p, IsSolution 1 1 1 1 1 1 (fun _ => 1 / 2) (fun _ => 0) x p := by
  rintro ⟨x, p, h⟩
  exact h.size_ne_zero 0 le_rfl (h.eqOn_size ⟨by norm_num, le_rfl⟩)

/-- **`φ_x ≤ 1` cannot be dropped.** For the payoffs `a = d = 1`, `b = c = 2`, the delays `1, 1`
and the history `x = 10`, `p = 1`, there is no solution: on `[0, 1]` the population would be
`-179 + 180 e^{-t}`, which vanishes before `t = 1`. -/
example : ¬ ∃ x p, IsSolution 1 2 2 1 1 1 (fun _ => 10) (fun _ => 1) x p := by
  rintro ⟨x, p, h⟩
  have hhist : ∀ s ∈ Icc (0 : ℝ) 1, x (s - 1) = 10 ∧ p (s - 1) = 1 := fun s hs =>
    ⟨h.eqOn_freq ⟨by simp; linarith [hs.1], by linarith [hs.2]⟩,
      h.eqOn_size ⟨by simp; linarith [hs.1], by linarith [hs.2]⟩⟩
  have hp0 : p 0 = 1 := h.eqOn_size ⟨by norm_num, le_rfl⟩
  have hpc : ContinuousOn p (Icc 0 1) := h.continuousOn_size.mono fun s hs => by
    simp only [mem_Ici]; linarith [hs.1, le_max_left (1 : ℝ) 1]
  have hp := eq_of_hasDerivWithinAt_neg_add (k := -179) hpc (fun s hs => by
    have := h.hasDerivWithinAt_size s hs.1
    rw [(hhist s ⟨hs.1, hs.2.le⟩).1, (hhist s ⟨hs.1, hs.2.le⟩).2] at this
    convert this using 1
    unfold payoff
    ring) (t := 1) ⟨zero_le_one, le_rfl⟩
  rw [hp0, sub_zero] at hp
  have hE : exp (-1) < 1 / 2 := by
    rw [exp_neg, inv_lt_comm₀ (exp_pos 1) (by norm_num)]
    linarith [exp_one_gt_d9]
  have hp1 : p 1 ≤ 0 := by rw [hp]; linarith
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one hpc ⟨hp1, by rw [hp0]; norm_num⟩
  exact h.size_ne_zero s hs.1 hs0

/-- **`τ_D > 0` cannot be dropped in the stag-hunt formula.** For `τ_D = 0` the formula gives
`0 ^ 0 = 1` (with `t / 0 = 0`), which is not a zero of `F` for `a = 2`, `β = 1/2`, `τ_C = 1`. -/
example (w : ℝ) :
    stationaryFunction 2 0 (1 / 2 * 2) (1 / 2 * 2) 1 0 (stagHuntFrequency 2 (1 / 2) 1 0 w) ≠ 0 := by
  have h1 : stagHuntFrequency 2 (1 / 2) 1 0 w = 1 := by
    simp [stagHuntFrequency]
  rw [h1, stationaryFunction_eq one_ne_zero (by rw [payoff_stagHunt_C]; norm_num)
    (by rw [payoff_stagHunt_D]; norm_num), growthRate, payoff_stagHunt_C, payoff_stagHunt_D]
  norm_num

/-- **Equal delays.** For the same payoffs as `isSolution_three`, `1/2` is stationary for the
delays `(1, 0)` but not for `(1, 1)`, where the stationary frequency is the mixed equilibrium,
the zero of `U_C - U_D`. -/
example : ¬ IsStationaryFrequency (3 * exp 1) (exp 1) 1 3 1 1 (1 / 2) := by
  rw [isStationaryFrequency_iff_payoff_eq zero_le_one ⟨by norm_num, by norm_num⟩
    (by rw [payoff_three]; positivity), payoff_three, payoff_one_three]
  have := exp_one_gt_d9
  intro h
  linarith

/-- **`b - d + c - a ≠ 0` cannot be dropped for the mixed equilibrium.** With all payoffs `1` and
equal delays `1`, the frequency `1/2` is stationary, while the formula `(b - d) / (b - d + c - a)`
gives `0 / 0 = 0`. -/
example : IsStationaryFrequency 1 1 1 1 1 1 (1 / 2) ∧
    ((1 : ℝ) - 1) / (1 - 1 + 1 - 1) ≠ 1 / 2 :=
  ⟨(isStationaryFrequency_iff_payoff_eq zero_le_one ⟨by norm_num, by norm_num⟩
    (by unfold payoff; norm_num)).2 rfl, by norm_num⟩

end DomainsTest.Biology.Dynamics.StrategyDependentDelays
