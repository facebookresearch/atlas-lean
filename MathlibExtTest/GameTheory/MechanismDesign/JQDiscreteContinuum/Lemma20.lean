/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.Lemma20
import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingBudgetInverse
import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiFunctions
import MathlibExt.GameTheory.MechanismDesign.JQContinuumEstimates
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for inequality (E1) of Lemma 20 (one process of SUBROUTINE)

Two concrete processes share the iteration data of the public test of inequality (8): `v* = 2`,
`γ = γ* = 3`, `δ* = 1/20`, `∆ = 1/1000`, `γ̄ = R⁻¹(R(3) + 1/1000) ∈ [2, 3)`, and the monopoly price
`v = 2`.

**Through `lemma20_E1_curves_full`.** Buyer `k` is the revenue curve `tent 2 (1/50)` (slope `2`
up to `q = 1/50`, then linear down to `0` at `1`) before the process and `tent 2 q̄` after it, with
`1 - q̄ = F̄ = diminishCDF (1/1000) 2 (49/50)`; one other buyer has the curve `tent 2 (1/50)`, and
`κ = 9/10` is a strict lower bound on `∏ (1 - q_i*) = 49/50` (`∆* = 1/600`). Every hypothesis is
proved: concavity, continuity, monopoly quantile and price, the slope bounds of both curves; the
support-top data with `ū = φ = 2`, `F = 1`; and for each `y ∈ [1, 2)` the data `p = φ' = 2`,
`F_p = 49/50`, `F̄_p = F̄`, where the virtual CDFs are computed from the curves (`49/50` on `[1, 2]`
and `1` above `2` before; at most `F̄` up to `2` after). Control: with the diminished curve replaced
by the zero curve (the buyer removed), every structural hypothesis still holds but (E1) is false,
its right side being `(4901/2500) e^{-Q(3)} - (99/50) e^{-Q(γ̄)} < 0`; only the DIMINISH relation
`1 - q̄ = diminishCDF ∆ v (1 - q)` fails.

**Through `lemma20_E1_integrated`, with step functions.** One buyer and no others (`d = 1`,
`κ = 1`, `∆* = 1/540`). The buyer's virtual value is
`2` with probability `q = 1/50` and negative otherwise, so its virtual CDF is
`D(x) = 49/50` for `x ≤ 2` and `1` for `x > 2` (left-continuous). DIMINISH by `∆ = 1/1000` at
the monopoly price `v = 2` gives `1 - q̄ = diminishCDF ∆ 2 (49/50) =: F̄`, and `D̄ = F̄` on
`(-∞, 2]`, `1` above.

* Positive: the Main Lemma 4 integrals `∫₁³ D = 99/50 = γ - 1 + q - v q` and
  `∫₁³ D̄ = 1 + F̄`, the tails of Lemma 21 (checked directly from `1/3000 ≤ Q(γ̄) - Q(3)` and
  `F̄ ≤ 1.96/1.99898`), and `lemma20_E1_integrated` gives (E1) for this process.
* Endpoints: the tail is `0` at `y = γ = 3` and `e^{-Q(3)} - e^{-Q(γ̄)} > 0` at `y = v = 2`.
* Control: with the buyer removed outright (`F̄` replaced by `1`), the tail at `y = 1` is
  negative, so the Lemma 21 premise fails; the DIMINISH value is what makes it hold.
-/

open Real Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
open MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation (alaeiV_le)
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
open Filter Topology

namespace MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.Lemma20

/-! ### The concrete process -/

noncomputable abbrev γb : ℝ := Rinv (R 3 + 1 / 1000)

theorem R_three_pos : 0 < R 3 := R_pos (by norm_num)
theorem R_γb : R γb = R 3 + 1 / 1000 := R_Rinv (by linarith [R_three_pos])
theorem one_lt_γb : 1 < γb := one_lt_Rinv (by linarith [R_three_pos])
theorem γb_lt_three : γb < 3 := by
  have h := Rinv_lt_Rinv R_three_pos (show R 3 < R 3 + 1 / 1000 by linarith)
  rwa [Rinv_R (by norm_num)] at h

/-- `1/3000 ≤ Q(γ̄) - Q(3) < 1/1000`. -/
theorem Q_drop : 1 / 3000 ≤ Q γb - Q 3 ∧ Q γb - Q 3 < 1 / 1000 := by
  have h := Q_sub_le_R_sub_le one_lt_γb γb_lt_three.le
  rw [R_γb, add_sub_cancel_left] at h
  have hx0 : 0 < Q γb - Q 3 :=
    sub_pos.2 (strictAntiOn_Q one_lt_γb (show (1 : ℝ) < 3 by norm_num) γb_lt_three)
  exact ⟨by linarith [h.2], by nlinarith [one_lt_γb, h.1]⟩

/-- The diminished value `F̄ = 1 - q̄` at the monopoly price `2`. -/
noncomputable abbrev Fb : ℝ := diminishCDF (1 / 1000) 2 (49 / 50)

theorem Fb_le : Fb ≤ 98 / 100 + 66 / 100000 := by
  have hE1 : Real.exp (-(1 / 1000)) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have hE0 : 1 - 1 / 1000 ≤ Real.exp (-(1 / 1000)) := by
    have := Real.add_one_le_exp (-(1 / 1000 : ℝ)); linarith
  have hden : (199898 : ℝ) / 100000 ≤
      2 * Real.exp (-(1 / 1000)) + (2 - 1) * (49 / 50) * (1 - Real.exp (-(1 / 1000))) := by
    nlinarith
  rw [Fb, diminishCDF, div_le_iff₀ (by linarith)]
  nlinarith

theorem Fb_pos : 0 < Fb := by
  have hE : 0 < Real.exp (-(1 / 1000 : ℝ)) := Real.exp_pos _
  have hE1 : Real.exp (-(1 / 1000 : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  rw [Fb, diminishCDF]
  apply div_pos (by norm_num)
  nlinarith

/-- A virtual CDF that is `c` up to `2` and `1` above. -/
noncomputable def step (c x : ℝ) : ℝ := if x ≤ 2 then c else 1

theorem integrableOn_step (c : ℝ) : IntegrableOn (step c) (Ioc 1 3) :=
  Measure.integrableOn_of_bounded (M := |c| + 1) (by simp)
    ((Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable)
    (ae_of_all _ fun x => by
      unfold step; split_ifs <;> simp [Real.norm_eq_abs])

/-- The integral of a two-piece function from `y` to `3`. -/
theorem integral_piece {A B y : ℝ} (hy : y ∈ Icc (1 : ℝ) 2) :
    ∫ x in y..3, (if x ≤ 2 then A else B) = (2 - y) * A + B := by
  have hm : Measurable fun x : ℝ => if x ≤ 2 then A else B :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => if x ≤ 2 then A else B) volume a b :=
    fun a b => (Measure.integrableOn_of_bounded (M := |A| + |B|) (by simp)
      hm.aestronglyMeasurable (ae_of_all _ fun x => by
        split_ifs <;> simp [Real.norm_eq_abs])).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi y 2) (hi 2 3),
    intervalIntegral.integral_of_le hy.2, intervalIntegral.integral_of_le (by norm_num),
    setIntegral_congr_fun (s := Ioc y 2) measurableSet_Ioc (g := fun _ => A) (fun x hx => by
      simp only [hx.2, ↓reduceIte]),
    setIntegral_congr_fun (s := Ioc 2 3) measurableSet_Ioc (g := fun _ => B) (fun x hx => by
      simp only [not_le.2 hx.1, ↓reduceIte])]
  simp [Real.volume_real_Ioc_of_le hy.2]
  norm_num

theorem integral_piece_upper {A B y : ℝ} (hy : y ∈ Icc (2 : ℝ) 3) :
    ∫ x in y..3, (if x ≤ 2 then A else B) = (3 - y) * B := by
  rw [intervalIntegral.integral_of_le hy.2, setIntegral_congr_fun measurableSet_Ioc
    (g := fun _ => B) (fun x hx => by simp only [not_le.2 (hy.1.trans_lt hx.1), ↓reduceIte])]
  simp [Real.volume_real_Ioc_of_le hy.2]

theorem tail_eq (c : ℝ) :
    (fun x => step (49 / 50) x * Real.exp (-Q 3) - step c x * Real.exp (-Q γb)) =
    fun x => if x ≤ 2 then 49 / 50 * Real.exp (-Q 3) - c * Real.exp (-Q γb)
      else Real.exp (-Q 3) - Real.exp (-Q γb) := by
  funext x; unfold step; split_ifs <;> ring

theorem exp_gap : 0 < Real.exp (-Q 3) - Real.exp (-Q γb) := by
  have := Real.exp_lt_exp.2 (show -Q γb < -Q 3 by linarith [Q_drop.1])
  linarith

/-- `(1 + 49/50) e^{-Q(3)} - (1 + F̄) e^{-Q(γ̄)} ≥ 0`. -/
theorem key_tail : 0 ≤ (49 / 50 * Real.exp (-Q 3) - Fb * Real.exp (-Q γb)) +
    (Real.exp (-Q 3) - Real.exp (-Q γb)) := by
  have hb : 0 < Real.exp (-Q γb) := Real.exp_pos _
  have hab : Real.exp (-Q 3) = Real.exp (-Q γb) * Real.exp (Q γb - Q 3) := by
    rw [← Real.exp_add]; ring_nf
  have hx : 1 + 1 / 3000 ≤ Real.exp (Q γb - Q 3) := by
    have := Real.add_one_le_exp (Q γb - Q 3); linarith [Q_drop.1]
  rw [hab]
  nlinarith [Fb_le]

/-- **Lemma 21 for the concrete process.** -/
theorem h21 : ∀ y ∈ Icc (1 : ℝ) 3, 0 ≤ ∫ x in y..3,
    (step (49 / 50) x * Real.exp (-Q 3) - step Fb x * Real.exp (-Q γb)) := by
  intro y hy
  rw [tail_eq Fb]
  rcases le_or_gt y 2 with h | h
  · rw [integral_piece ⟨hy.1, h⟩]
    have hg := exp_gap
    have hk := key_tail
    rcases le_or_gt 0 (49 / 50 * Real.exp (-Q 3) - Fb * Real.exp (-Q γb)) with hA | hA
    · nlinarith
    · nlinarith [hy.1]
  · rw [integral_piece_upper ⟨h.le, hy.2⟩]
    exact mul_nonneg (by linarith [hy.2]) exp_gap.le

/-! ### Positive case: (E1) for the concrete process -/

theorem slack_two : R 3 + Real.log (1 + 2 * (1 / 50) / (1 - 1 / 50)) ≤ R 2 - 1 / 20 := by
  have h3 := alaeiV_le (show (1 : ℝ) < 3 by norm_num)
  have h2 := inv_le_R (show (1 : ℝ) < 2 by norm_num)
  have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 51 / 49 by norm_num)
  have e : (1 : ℝ) + 2 * (1 / 50) / (1 - 1 / 50) = 51 / 49 := by norm_num
  rw [e]
  norm_num at h3 h2 hlog ⊢
  linarith

theorem integral_step (c : ℝ) : ∫ x in (1 : ℝ)..3, step c x = c + 1 := by
  have := integral_piece (A := c) (B := 1) (y := 1) ⟨le_rfl, by norm_num⟩
  unfold step; rw [this]; ring

/-- **(E1) for the concrete process**, from `lemma20_E1_integrated`. -/
theorem E1_concrete : ∫ x in γb..3, (Real.exp (-Q x) - Real.exp (-Q γb)) ≤
    ∫ x in (1 : ℝ)..3, (fun _ => (1 : ℝ)) x *
      (step (49 / 50) x * Real.exp (-Q 3) - step Fb x * Real.exp (-Q γb)) :=
  lemma20_E1_integrated (vs := 2) (v := 2) (γs := 3) (γ := 3) (δs := 1 / 20) (κ := 1)
    (Ds := 1 / 540) (D := 1 / 1000) (q := 1 / 50) (q' := 1 - Fb)
    (by norm_num) le_rfl (by norm_num) one_lt_γb γb_lt_three le_rfl R_γb (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) one_pos le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Fb]) slack_two (fun _ _ _ _ _ => le_rfl) le_rfl
    (integrableOn_step _) (integrableOn_step _)
    (by rw [integral_step]; norm_num) (by rw [integral_step]; ring) h21

/-! ### Endpoints -/

example : ∫ x in (3 : ℝ)..3,
    (step (49 / 50) x * Real.exp (-Q 3) - step Fb x * Real.exp (-Q γb)) = 0 := by simp

example : 0 < ∫ x in (2 : ℝ)..3,
    (step (49 / 50) x * Real.exp (-Q 3) - step Fb x * Real.exp (-Q γb)) := by
  rw [tail_eq Fb, integral_piece_upper ⟨le_rfl, by norm_num⟩]
  linarith [exp_gap]

/-! ### Control: removing the buyer outright breaks Lemma 21 -/

-- With `D̄ = 1` (the buyer removed instead of diminished), the tail at `y = 1` is
-- `(1 + 49/50) e^{-Q(3)} - 2 e^{-Q(γ̄)} < 0`, because `e^{Q(γ̄) - Q(3)} ≤ 1000/999 < 100/99`.
example : ¬ (0 ≤ ∫ x in (1 : ℝ)..3,
    (step (49 / 50) x * Real.exp (-Q 3) - step 1 x * Real.exp (-Q γb))) := by
  rw [tail_eq 1, integral_piece ⟨le_rfl, by norm_num⟩]
  have hb : 0 < Real.exp (-Q γb) := Real.exp_pos _
  have hab : Real.exp (-Q 3) = Real.exp (-Q γb) * Real.exp (Q γb - Q 3) := by
    rw [← Real.exp_add]; ring_nf
  have hx : Real.exp (Q γb - Q 3) < 1 / (1 - (Q γb - Q 3)) :=
    Real.exp_bound_div_one_sub_of_interval' (by linarith [Q_drop.1]) (by linarith [Q_drop.2])
  have hinv : 1 / (1 - (Q γb - Q 3)) ≤ 1000 / 999 := by
    rw [div_le_div_iff₀ (by linarith [Q_drop.2]) (by norm_num)]; linarith [Q_drop.2]
  rw [hab, not_le]
  nlinarith

/-! ### The full form on revenue curves

Buyer `k` before the process is the curve `tent 2 (1/50)`: slope `2` up to its monopoly quantile
`q = 1/50`, then linear down to `0` at `1`. After the process it is `tent 2 q̄` with
`1 - q̄ = F̄ = diminishCDF (1/1000) 2 (49/50)`, the DIMINISH value at the monopoly price `2`. One
other buyer has the curve `tent 2 (1/50)`, and `κ = 9/10` is a strict lower bound on
`∏ (1 - q_i*) = 49/50`. Every hypothesis of `lemma20_E1_curves_full` is proved below, with
`ū = φ = 2`, `F = 1`, and, for `y ∈ [1, 2)`, `p = φ' = 2`, `F_p = 49/50`, `F̄_p = F̄`. -/

/-- Slope `v` up to the quantile `q`, then linear down to `0` at `1`. -/
noncomputable def tent (v q u : ℝ) : ℝ := min (v * u) (v * q * (1 - u) / (1 - q))

section Tent

variable {v q : ℝ}

theorem tent_concave : ConcaveOn ℝ (Icc 0 1) (tent v q) := by
  refine ConcaveOn.inf ?_ ?_ <;> refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩ <;>
    simp only [smul_eq_mul] <;> (have : b = 1 - a := by linarith) <;> subst this <;> ring

theorem tent_continuous : ContinuousOn (tent v q) (Icc 0 1) :=
  ContinuousOn.inf (by fun_prop) (by fun_prop)

theorem tent_zero (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) : tent v q 0 = 0 := by
  have : 0 ≤ v * q * (1 - 0) / (1 - q) := div_nonneg (by nlinarith) (by linarith)
  unfold tent; rw [mul_zero, min_eq_left this]

theorem tent_at (hq1 : q < 1) : tent v q q = v * q := by
  unfold tent; rw [min_eq_left (le_of_eq (by field_simp [show 1 - q ≠ 0 by linarith]))]

theorem tent_le (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ x ∈ Icc (0 : ℝ) 1, tent v q x ≤ tent v q q := by
  intro x hx
  rw [tent_at hq1]
  rcases le_total x q with h | h
  · exact (min_le_left _ _).trans (by nlinarith)
  · refine (min_le_right _ _).trans ((div_le_iff₀ (by linarith)).2 ?_)
    nlinarith [mul_pos hv hq0]

theorem rightSlope_tent_lt (hv : 0 < v) (hq1 : q < 1) {u : ℝ} (hu : u < q) :
    rightSlope (tent v q) u = v := by
  have hle : ∀ x, x ≤ q → v * x ≤ v * q * (1 - x) / (1 - q) := fun x hx => by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have heq : tent v q =ᶠ[𝓝[Ioi u] u] fun x => v * x := by
    filter_upwards [Ioo_mem_nhdsGT hu] with x hx
    exact min_eq_left (hle x hx.2.le)
  change derivWithin (tent v q) (Ioi u) u = v
  rw [heq.derivWithin_eq (min_eq_left (hle u hu.le))]
  exact ((hasDerivAt_id' u).const_mul v).hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_Ioi u) |>.trans (by ring)

theorem rightSlope_tent_ge (hv : 0 < v) (hq1 : q < 1) {u : ℝ} (hu : q ≤ u) :
    rightSlope (tent v q) u = -(v * q / (1 - q)) := by
  have hle : ∀ x, q ≤ x → v * q * (1 - x) / (1 - q) ≤ v * x := fun x hx => by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have heq : tent v q =ᶠ[𝓝[Ioi u] u] fun x => v * q * (1 - x) / (1 - q) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : u < x)
    exact min_eq_right (hle x (hu.trans hx.le))
  change derivWithin (tent v q) (Ioi u) u = -(v * q / (1 - q))
  rw [heq.derivWithin_eq (min_eq_right (hle u hu))]
  have h : HasDerivAt (fun x : ℝ => v * q * (1 - x) / (1 - q)) (-(v * q / (1 - q))) u := by
    have := (((hasDerivAt_id' u).const_sub 1).const_mul (v * q)).div_const (1 - q)
    convert this using 1; ring
  exact h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi u)

theorem tent_C1 (hq1 : q < 1) (hv1 : 1 ≤ v) : ∀ u ∈ Ioo 0 q, 1 ≤ rightSlope (tent v q) u :=
  fun u hu => by rw [rightSlope_tent_lt (by linarith) hq1 hu.2]; exact hv1

theorem tent_top (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) {γ : ℝ} (hvγ : v ≤ γ) :
    ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope (tent v q) u ≤ γ := by
  intro u _
  rcases lt_or_ge u q with h | h
  · rw [rightSlope_tent_lt hv hq1 h]; exact hvγ
  · rw [rightSlope_tent_ge hv hq1 h]
    have : 0 ≤ v * q / (1 - q) := div_nonneg (by nlinarith) (by linarith)
    linarith

/-- Below the monopoly price: `Pr[Φ < x] ≤ 1 - q` for `x ≤ v`, since `Φ = v` on `(0, q)`. -/
theorem virtualCDF_tent_le (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) {x : ℝ} (hx : x ≤ v) :
    virtualCDF (tent v q) x ≤ 1 - q := by
  have hle : q ≤ virtualQuantile (tent v q) x := by
    refine le_of_forall_lt fun c hc => ?_
    obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt hc hq0)
    refine lt_of_lt_of_le (lt_of_le_of_lt (le_max_left c 0) hu1)
      (le_csSup (bddAbove_insert_virtualSet x) (mem_insert_of_mem _ ⟨⟨?_, hu2.trans hq1⟩, ?_⟩))
    · exact lt_of_le_of_lt (le_max_right c 0) hu1
    · rw [rightSlope_tent_lt hv hq1 hu2]; exact hx
  rw [virtualCDF, virtualLaw_real_Iio tent_concave]
  linarith

/-- On `(0, 1]`: `Pr[Φ < x] = 1 - q` (`virtualLaw_real_Iio_eq_of_le_one`). -/
theorem virtualCDF_tent_of_le_one (hq0 : 0 < q) (hq1 : q < 1) (hv1 : 1 ≤ v) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) : virtualCDF (tent v q) x = 1 - q :=
  virtualLaw_real_Iio_eq_of_le_one tent_concave ⟨hq0.le, hq1.le⟩
    (tent_le (by linarith) hq0 hq1) (tent_C1 hq1 hv1) hx

/-- Above the monopoly price: `Pr[Φ < x] = 1` for `x > v`. -/
theorem virtualCDF_tent_of_gt (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) {x : ℝ} (hx : v < x) :
    virtualCDF (tent v q) x = 1 := by
  rw [virtualCDF, virtualLaw_real_Iio tent_concave,
    virtualQuantile_eq_zero (tent_top hv hq0 hq1 le_rfl) hx, sub_zero]

end Tent

theorem q50 : (0 : ℝ) < 1 / 50 ∧ (1 : ℝ) / 50 < 1 := ⟨by norm_num, by norm_num⟩

/-- The quantile after DIMINISH: `q̄ = 1 - F̄ ∈ (0, 1)`. -/
noncomputable abbrev qb : ℝ := 1 - Fb

theorem qb_mem : 0 < qb ∧ qb < 1 := ⟨by linarith [Fb_le], by linarith [Fb_pos]⟩

theorem R_three_le : R 3 ≤ 3 / 8 := by
  have := alaeiV_le (show (1 : ℝ) < 3 by norm_num); norm_num at this; linarith

theorem half_le_R_two : 1 / 2 ≤ R 2 := by
  have := inv_le_R (show (1 : ℝ) < 2 by norm_num); norm_num at this ⊢; linarith

/-- `ū = 2 ≤ γ̄`, since `R(3) + 1/1000 < R(2)`. -/
theorem two_le_γb : 2 ≤ γb := by
  by_contra h
  push Not at h
  have := strictAntiOn_R one_lt_γb (show (1 : ℝ) < 2 by norm_num) h
  linarith [R_γb, R_three_le, half_le_R_two]

theorem intervalIntegrable_piece (A B a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => if x ≤ 2 then A else B) volume a b :=
  (Measure.integrableOn_of_bounded (M := |A| + |B|) (by simp)
    (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
    (ae_of_all _ fun x => by
      split_ifs <;> simp [Real.norm_eq_abs])).intervalIntegrable

/-- The before curve's virtual CDF is the step `49/50` on `[1, 2]`, `1` on `(2, 3]`. -/
theorem virtualCDF_before {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 3) :
    virtualCDF (tent 2 (1 / 50)) x = if x ≤ 2 then 49 / 50 else 1 := by
  split_ifs with h
  · refine le_antisymm ((virtualCDF_tent_le two_pos q50.1 q50.2 h).trans (by norm_num)) ?_
    rw [← show virtualCDF (tent 2 (1 / 50)) 1 = 49 / 50 by
      rw [virtualCDF_tent_of_le_one q50.1 q50.2 one_le_two ⟨one_pos, le_rfl⟩]; norm_num]
    exact virtualCDF_monotone _ hx.1
  · exact virtualCDF_tent_of_gt two_pos q50.1 q50.2 (not_le.1 h)

/-- **(E1) through `lemma20_E1_curves_full`**, for the before curve `tent 2 (1/50)`, the
diminished curve `tent 2 q̄`, one other buyer `tent 2 (1/50)` and `κ = 9/10`. -/
theorem E1_full : ∫ x in γb..3, (Real.exp (-Q x) - Real.exp (-Q γb)) ≤
    ∫ x in (1 : ℝ)..3, (∏ _i : Fin 1, virtualCDF (tent 2 (1 / 50)) x) *
      (virtualCDF (tent 2 (1 / 50)) x * Real.exp (-Q 3) -
        virtualCDF (tent 2 qb) x * Real.exp (-Q γb)) := by
  have hq := q50
  have hb := qb_mem
  have hlower : ∀ y ∈ Ico (1 : ℝ) 2, ∃ (p φ' Fp Fp' : ℝ),
      2 ≤ p ∧ p ≤ γb ∧ y ≤ φ' ∧ φ' ≤ 3 ∧ 0 < Fp ∧ Fp ≤ 1 ∧
      Fp' = p * Fp / (p * Real.exp (-(1 / 1000)) + (p - 1) * Fp * (1 - Real.exp (-(1 / 1000)))) ∧
      (3 - y) - (p - y) * (1 - Fp) ≤ ∫ x in y..3, virtualCDF (tent 2 (1 / 50)) x ∧
      (∀ x ∈ Ioo y φ', virtualCDF (tent 2 qb) x ≤ Fp') ∧
      ∫ x in φ'..3, virtualCDF (tent 2 qb) x ≤ (3 - φ') - (p - φ') * (1 - Fp') ∧
      R 3 + Real.log (1 + p * (1 - Fp) / Fp) ≤ R p - 1 / 20 := by
    intro y hy
    refine ⟨2, 2, 49 / 50, Fb, le_rfl, two_le_γb, hy.2.le, by norm_num, by norm_num, by norm_num,
      rfl, ?_, fun x hx => ?_, ?_, ?_⟩
    · have hmono := intervalIntegral.integral_mono_on (show y ≤ 3 by linarith [hy.2])
        (intervalIntegrable_piece (49 / 50) 1 y 3) ((virtualCDF_monotone _).intervalIntegrable)
        (fun x hx => (virtualCDF_before ⟨hy.1.trans hx.1, hx.2⟩).ge)
      rw [integral_piece ⟨hy.1, hy.2.le⟩] at hmono
      linarith
    · have := virtualCDF_tent_le two_pos hb.1 hb.2 hx.2.le
      simp only [qb, sub_sub_cancel] at this
      exact this
    · have := intervalIntegral.integral_mono_on (show (2 : ℝ) ≤ 3 by norm_num)
        ((virtualCDF_monotone (tent 2 qb)).intervalIntegrable)
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 2 3)
        (fun x _ => (measureReal_le_one : virtualCDF (tent 2 qb) x ≤ 1))
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    · have := slack_two
      convert this using 3; norm_num
  exact lemma20_E1_curves_full (Finset.univ : Finset (Fin 1)) (fun _ => tent 2 (1 / 50))
    (qo := fun _ => 1 / 50) (qs := fun _ => 1 / 50) (κ := 9 / 10) (γs := 3) (Ds := 1 / 600)
    (δs := 1 / 20) (vs := 2) (D := 1 / 1000) (v := 2) (q := 1 / 50) (q' := qb) (u' := 2)
    (φu := 2) (Fu := 1)
    (by norm_num) le_rfl (by norm_num) one_lt_γb γb_lt_three le_rfl R_γb (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) slack_two
    (fun _ _ => by rw [virtualCDF_tent_of_le_one hq.1 hq.2 one_le_two ⟨one_pos, le_rfl⟩])
    (fun _ _ => le_rfl) (fun _ _ => by norm_num) (by simp; norm_num)
    tent_concave tent_continuous (tent_zero two_pos hq.1 hq.2) ⟨hq.1.le, hq.2⟩
    (tent_le two_pos hq.1 hq.2) (tent_at hq.2) (tent_C1 hq.2 one_le_two)
    (tent_top two_pos hq.1 hq.2 (by norm_num))
    tent_concave tent_continuous (tent_zero two_pos hb.1 hb.2) ⟨hb.1.le, hb.2.le⟩
    (tent_le two_pos hb.1 hb.2) (tent_at hb.2) (tent_C1 hb.2 one_le_two)
    (tent_top two_pos hb.1 hb.2 (by norm_num))
    (by simp only [qb, sub_sub_cancel]; norm_num [Fb])
    one_lt_two two_le_γb one_le_two le_rfl one_pos le_rfl
    (by simp [pricingPotential])
    (by
      rw [intervalIntegral.integral_of_le (by norm_num),
        setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ)) (fun x hx => by
          simp only [virtualCDF_tent_of_gt two_pos hq.1 hq.2 hx.1, sub_self])]
      simp)
    hlower

/-! ### Control: the DIMINISH relation is needed in the full form -/

/-- The zero curve: every right slope is `0`, so `Pr[Φ < x] = 1` for `x > 0`. -/
theorem virtualCDF_zero {x : ℝ} (hx : 0 < x) : virtualCDF (fun _ => (0 : ℝ)) x = 1 := by
  have hs : ∀ u, rightSlope (fun _ : ℝ => (0 : ℝ)) u = 0 := fun u => by simp [rightSlope]
  rw [virtualCDF, virtualLaw_real_Iio (concaveOn_const _ (convex_Icc 0 1)),
    virtualQuantile_eq_zero (fun u _ => (hs u).le) hx, sub_zero]

-- Replacing the diminished curve by the zero curve (the buyer removed, `q̄ = 0`; concave,
-- continuous, maximized at `0` with `r̄(0) = 2 · 0`, slope hypotheses vacuous or true) makes
-- (E1) false: the right side is `(4901/2500) e^{-Q(3)} - (99/50) e^{-Q(γ̄)} < 0`, the left side
-- is nonnegative. Only `1 - q̄ = diminishCDF ∆ v (1 - q)` fails, since `F̄ ≠ 1`.
example : ¬ (∫ x in γb..3, (Real.exp (-Q x) - Real.exp (-Q γb)) ≤
    ∫ x in (1 : ℝ)..3, (∏ _i : Fin 1, virtualCDF (tent 2 (1 / 50)) x) *
      (virtualCDF (tent 2 (1 / 50)) x * Real.exp (-Q 3) -
        virtualCDF (fun _ => (0 : ℝ)) x * Real.exp (-Q γb))) ∧
    1 - 0 ≠ diminishCDF (1 / 1000) 2 (1 - 1 / 50) := by
  set a := Real.exp (-Q 3)
  set b := Real.exp (-Q γb)
  have hrhs : ∫ x in (1 : ℝ)..3, (∏ _i : Fin 1, virtualCDF (tent 2 (1 / 50)) x) *
      (virtualCDF (tent 2 (1 / 50)) x * a - virtualCDF (fun _ => (0 : ℝ)) x * b) =
      (2 - 1) * (49 / 50 * (49 / 50 * a - b)) + 1 * (1 * a - b) := by
    rw [intervalIntegral.integral_congr (g := fun x => if x ≤ 2 then 49 / 50 * (49 / 50 * a - b)
      else 1 * (1 * a - b)) (fun x hx => ?_)]
    · exact integral_piece ⟨le_rfl, one_le_two⟩
    · rw [uIcc_of_le (by norm_num)] at hx
      simp only [Fin.prod_univ_one, virtualCDF_before hx, virtualCDF_zero (by linarith [hx.1])]
      split_ifs <;> ring
  have hlhs : 0 ≤ ∫ x in γb..3, (Real.exp (-Q x) - b) :=
    intervalIntegral.integral_nonneg γb_lt_three.le fun x hx => sub_nonneg.2 (Real.exp_le_exp.2
      (neg_le_neg (strictAntiOn_Q.antitoneOn one_lt_γb (one_lt_γb.trans_le hx.1) hx.1)))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hrhs] at h
    have hb : 0 < b := Real.exp_pos _
    have hab : a = b * Real.exp (Q γb - Q 3) := by
      simp only [a, b]; rw [← Real.exp_add]; ring_nf
    have hx : Real.exp (Q γb - Q 3) < 1 / (1 - (Q γb - Q 3)) :=
      Real.exp_bound_div_one_sub_of_interval' (by linarith [Q_drop.1]) (by linarith [Q_drop.2])
    have hinv : 1 / (1 - (Q γb - Q 3)) ≤ 1000 / 999 := by
      rw [div_le_div_iff₀ (by linarith [Q_drop.2]) (by norm_num)]; linarith [Q_drop.2]
    rw [hab] at h
    nlinarith
  · have := Fb_le
    norm_num [Fb] at h this
    linarith

/-! ### Axioms -/

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.Lemma20.0.MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.Lemma20.E1_concrete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms E1_concrete

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.Lemma20.0.MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.Lemma20.E1_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms E1_full

end MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.Lemma20
