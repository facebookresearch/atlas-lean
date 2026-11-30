/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Keyfitz's life-table entropy

For a mortality rate that is nonnegative and interval integrable on every `[0, x]` for
`x ≥ 0`, and bounded below by a positive constant beyond some age, the derivative at zero of
life expectancy under the proportional change `(1 + δ) μ` is `-H e₀`. The lower bound on
late-age mortality gives exponential decay and justifies differentiation under the integral.

## References

* Nathan Keyfitz, *What Difference Would It Make If Cancer Were Eradicated? An Examination of
  the Taeuber Paradox*, Demography 14 (1977), 411–418, pp. 412–413.
* Nathan Keyfitz and Hal Caswell, *Applied Mathematical Demography*, 3rd ed., Springer
  (2005), §4.3.1.
* Oscar E. Fernandez and Hiram Beltrán-Sánchez, *The entropy of the life table: A reappraisal*,
  Theoretical Population Biology 104 (2015), 26–45, §2.1, eqs. (2.3)–(2.4), and §2.5, eq. (2.13).
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.KeyfitzEntropyWanted

open Filter MeasureTheory Real Set
open scoped Topology

/-- **Survival** under the mortality rate `μ`: `l(x) = exp(-∫_0^x μ)`. -/
noncomputable def survival (μ : ℝ → ℝ) (x : ℝ) : ℝ :=
  exp (-∫ a in (0 : ℝ)..x, μ a)

/-- **Life expectancy at birth** for survival `l`: `e₀ = ∫_0^∞ l`. -/
noncomputable def lifeExpectancy (l : ℝ → ℝ) : ℝ :=
  ∫ x in Set.Ioi 0, l x

/-- **Keyfitz's life-table entropy** `H = -∫_0^∞ l ln l / ∫_0^∞ l`. -/
noncomputable def keyfitzEntropy (l : ℝ → ℝ) : ℝ :=
  -(∫ x in Set.Ioi 0, l x * log (l x)) / lifeExpectancy l

/-- **Keyfitz's entropy formula** (Keyfitz 1977; Fernandez and Beltrán-Sánchez 2015, §2.1). Let
`μ ≥ 0` be integrable on every interval `[0, x]` and bounded below by a constant `c > 0` beyond
some age. Then the life expectancy `∫_0^∞ l^{1+δ}` under the proportionally changed rates
`(1 + δ) μ` is differentiable in `δ` at `δ = 0`, with derivative `-H e₀`, where `e₀` and `H`
are the life expectancy and the life-table entropy of the original survival curve, integrals
running over `[0, ∞)`. Hence `e₀(δ)/e₀ = 1 - δ H + o(δ)`.

Sources: Fernandez and Beltrán-Sánchez (2015), §2.1, eqs. (2.3)–(2.4), and §2.5, eq. (2.13);
Keyfitz (1977), pp. 412–413. -/
theorem hasDerivAt_lifeExpectancy_proportional {μ : ℝ → ℝ}
    (hμ : ∀ x, 0 ≤ x → IntervalIntegrable μ volume 0 x) (hμ0 : ∀ x, 0 ≤ x → 0 ≤ μ x)
    (hμc : ∃ c > 0, ∃ A, ∀ x, A ≤ x → c ≤ μ x) :
    HasDerivAt (fun δ => lifeExpectancy (survival (fun a => (1 + δ) * μ a)))
      (-(keyfitzEntropy (survival μ) * lifeExpectancy (survival μ))) 0 := by
  obtain ⟨c, hc, cutoff, hcutoff⟩ := hμc
  let B := max 0 cutoff
  let A (x : ℝ) := ∫ a in (0 : ℝ)..x, μ a
  let m := volume.restrict (Ioi (0 : ℝ))
  have hB : 0 ≤ B := le_max_left _ _
  have hA0 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ A x :=
    intervalIntegral.integral_nonneg hx fun y hy => hμ0 y hy.1
  -- Split the cumulative mortality at the start of the positive lower bound.
  have hA {x : ℝ} (hx : 0 ≤ x) : c * (x - B) ≤ A x := by
    rcases le_total x B with hxB | hBx
    · exact (mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr hxB)).trans (hA0 hx)
    · have hBi := (hμ B hB).symm.trans (hμ x hx)
      have htail : c * (x - B) ≤ ∫ a in B..x, μ a := by
        simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (x - B) c] using
          intervalIntegral.integral_mono_on hBx intervalIntegrable_const hBi
            (fun y hy => hcutoff y ((le_max_right 0 cutoff).trans hy.1))
      calc
        c * (x - B) ≤ ∫ a in B..x, μ a := htail
        _ ≤ A B + ∫ a in B..x, μ a := le_add_of_nonneg_left (hA0 hB)
        _ = A x := intervalIntegral.integral_add_adjacent_intervals (hμ B hB) hBi
  have hAcont : ContinuousOn A (Ioi 0) := by
    intro x hx
    have hx0 : 0 < x := hx
    have hx1 : x < x + 1 := by linarith
    have hright : 0 ≤ x + 1 := by linarith
    have hlocal := intervalIntegral.continuousOn_primitive_interval' (hμ (x + 1) hright)
      (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 (x + 1))
    rw [uIcc_of_le hright] at hlocal
    exact ((hlocal x ⟨hx0.le, hx1.le⟩).continuousAt (Icc_mem_nhds hx0 hx1)).continuousWithinAt
  let F (δ x : ℝ) := exp (-(1 + δ) * A x)
  let F' (δ x : ℝ) := -A x * F δ x
  have hFmeas (δ : ℝ) : AEStronglyMeasurable (F δ) m :=
    (continuous_exp.comp_continuousOn (continuousOn_const.mul hAcont)).aestronglyMeasurable
      measurableSet_Ioi
  have hF'meas : AEStronglyMeasurable (F' 0) m :=
    (hAcont.neg.aestronglyMeasurable measurableSet_Ioi).mul (hFmeas 0)
  let bound (x : ℝ) := (4 * exp (c * B / 4)) * exp (-(c / 4) * x)
  have hbound : Integrable bound m :=
    (integrableOn_exp_mul_Ioi (by linarith : -(c / 4) < 0) 0).const_mul _
  have hmajor {x : ℝ} (hx : 0 ≤ x) : 4 * exp (-A x / 4) ≤ bound x := by
    have hle : -A x / 4 ≤ c * B / 4 + -(c / 4) * x := by linarith [hA hx]
    simpa only [bound, exp_add, mul_assoc] using mul_le_mul_of_nonneg_left (exp_le_exp.mpr hle)
      (by norm_num : (0 : ℝ) ≤ 4)
  have hae : ∀ᵐ x ∂m, x ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
  have hFint : Integrable (F 0) m := by
    refine hbound.mono' (hFmeas 0) (hae.mono fun x hx => ?_)
    have hx0 : 0 ≤ x := le_of_lt hx
    change ‖exp (-(1 + 0) * A x)‖ ≤ bound x
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), add_zero, neg_one_mul]
    calc
      exp (-A x) ≤ exp (-A x / 4) := exp_le_exp.mpr (by linarith [hA0 hx0])
      _ ≤ 4 * exp (-A x / 4) := by linarith [exp_pos (-A x / 4)]
      _ ≤ bound x := hmajor hx0
  have hF'bound : ∀ᵐ x ∂m, ∀ δ ∈ Metric.ball (0 : ℝ) (1 / 2), ‖F' δ x‖ ≤ bound x := by
    refine hae.mono fun x hx δ hδ => ?_
    have hx0 : 0 ≤ x := le_of_lt hx
    have hδ' : -(1 / 2 : ℝ) < δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hδ
      exact hδ.1
    have hscaled : -(1 + δ) * A x ≤ -A x / 2 := by
      calc
        -(1 + δ) * A x ≤ -(1 / 2) * A x :=
          mul_le_mul_of_nonneg_right (by linarith) (hA0 hx0)
        _ = -A x / 2 := by ring
    have hlin : A x ≤ 4 * exp (A x / 4) := by linarith [add_one_le_exp (A x / 4)]
    change ‖-A x * exp (-(1 + δ) * A x)‖ ≤ bound x
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (hA0 hx0), abs_of_pos (exp_pos _)]
    calc
      A x * exp (-(1 + δ) * A x) ≤ (4 * exp (A x / 4)) * exp (-A x / 2) :=
        mul_le_mul hlin (exp_le_exp.mpr hscaled) (exp_pos _).le (by positivity)
      _ = 4 * exp (-A x / 4) := by rw [mul_assoc, ← exp_add]; congr 2; ring
      _ ≤ bound x := hmajor hx0
  have hdiff (x δ : ℝ) : HasDerivAt (fun t => F t x) (F' δ x) δ := by
    have h : HasDerivAt (fun t : ℝ => -(1 + t) * A x) (-A x) δ := by
      simpa only [Pi.neg_apply, id_eq, neg_one_mul] using
        ((hasDerivAt_id δ).const_add 1).neg.mul_const (A x)
    change HasDerivAt (fun t => exp (-(1 + t) * A x)) (-A x * exp (-(1 + δ) * A x)) δ
    rw [mul_comm (-A x)]
    exact h.exp
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
    (Eventually.of_forall hFmeas) hFint hF'meas hF'bound hbound
    (Eventually.of_forall fun x δ _ => hdiff x δ)).2
  have hpos : 0 < lifeExpectancy (survival μ) := by
    have hm : m ≠ 0 := by
      intro hm
      have h := congrArg (fun ν : Measure ℝ => ν (Ioi 0)) hm
      simp [m, Measure.restrict_apply, measurableSet_Ioi, Real.volume_Ioi] at h
    let : NeZero m := ⟨hm⟩
    exact integral_exp_pos (show Integrable (fun x => exp (-A x)) m by simpa [F] using hFint)
  have hfamily : (fun δ => lifeExpectancy (survival (fun a => (1 + δ) * μ a))) =
      (fun δ => ∫ x, F δ x ∂m) := by
    funext δ
    simp only [lifeExpectancy, survival, intervalIntegral.integral_const_mul, F, A, m, neg_mul]
  rw [hfamily, keyfitzEntropy, div_mul_cancel₀ _ hpos.ne', neg_neg]
  simpa only [F', F, add_zero, neg_one_mul, survival, A, m, log_exp, mul_comm] using hderiv

end WantedExt.Biology.Ecology.KeyfitzEntropyWanted
