/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIRSingleSwitchIntervention
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Optimality of a single switch among measurable SIR controls

For each controlled trajectory, compare it with the single switch that reaches the same
terminal susceptible fraction. This switch front-loads infections: its susceptible fraction is
never higher than the competitor's. An integrating factor for the total susceptible and infected
fraction then compares terminal values and detects equality throughout the window.

## References

* [D. I. Ketcheson, *Optimal control of an SIR epidemic through finite-time non-pharmaceutical
  intervention* (§3, Theorem 3)][ketcheson2021optimal].
-/

namespace WantedExt.Biology.Epidemiology.SIRSingleSwitchInterventionWanted

open Real Set Filter MeasureTheory
open scoped Topology
open MathlibExt.Biology.Epidemiology.SIR Domains.Biology.Epidemiology.SIRSingleSwitchIntervention

-- Keep the common initial condition explicit in comparisons between trajectories.
private structure Course (γ σ₀ T x₀ y₀ : ℝ) where
  σ : ℝ → ℝ
  x : ℝ → ℝ
  y : ℝ → ℝ
  adm : IsAdmissibleControl σ₀ T σ
  sol : IsControlledSolution γ T σ x y
  startX : x 0 = x₀
  startY : y 0 = y₀
  population : x₀ + y₀ ≤ 1

variable {γ σ₀ T x₀ y₀ : ℝ}

private def Course.mass (p : Course γ σ₀ T x₀ y₀) (t : ℝ) : ℝ := p.x t + p.y t

private lemma Course.mass_cont (p : Course γ σ₀ T x₀ y₀) : ContinuousOn p.mass (Icc 0 T) :=
  p.sol.continuousOn_susceptible.add p.sol.continuousOn_infected

private lemma Course.xpos (p : Course γ σ₀ T x₀ y₀) (hx : 0 < x₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 < p.x t :=
  p.sol.susceptible_pos p.adm (ht.1.trans ht.2) (by simpa only [p.startX] using hx) ht

private lemma Course.ypos (p : Course γ σ₀ T x₀ y₀) (hy : 0 < y₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 < p.y t :=
  p.sol.infected_pos p.adm (ht.1.trans ht.2) (by simpa only [p.startY] using hy) ht

-- The mass has an ordinary derivative even when the control is only measurable.
private lemma primitive_deriv {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 T)) {t : ℝ}
    (ht : t ∈ Ioo 0 T) : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, f s) (f t) t := by
  have hsub : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1.le]
    exact Icc_subset_Icc le_rfl ht.2.le
  exact intervalIntegral.integral_hasDerivAt_right (hc.mono hsub).intervalIntegrable
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hc.mono Ioo_subset_Icc_self) t ht)
    ((hc t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2))

private lemma Course.mass_deriv (p : Course γ σ₀ T x₀ y₀) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt p.mass (-(γ * p.y t)) t := by
  have hd := ((primitive_deriv p.sol.continuousOn_infected ht).const_mul γ).const_sub
    (p.x 0 + p.y 0)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact p.sol.add_eq p.adm (ht.1.trans ht.2).le hs

private noncomputable def weight (k : ℝ → ℝ) (t : ℝ) := exp (-∫ s in (0 : ℝ)..t, k s)

-- If g' ≥ k g then its integrating factor times g is nondecreasing.
private lemma weighted_mono {b : ℝ} {g d k : ℝ → ℝ} (hb : 0 ≤ b)
    (hg : ContinuousOn g (Icc 0 b)) (hk : ContinuousOn k (Icc 0 b))
    (hd : ∀ t ∈ Ioo 0 b, HasDerivAt g (d t) t)
    (hle : ∀ t ∈ Ioo 0 b, k t * g t ≤ d t) :
    MonotoneOn (fun t => weight k t * g t) (Icc 0 b) := by
  have hi : IntervalIntegrable k volume 0 b := ((uIcc_of_le hb).symm ▸ hk).intervalIntegrable
  have hc := intervalIntegral.continuousOn_primitive_interval' hi (a := 0) left_mem_uIcc
  rw [uIcc_of_le hb] at hc
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    ((continuous_exp.comp_continuousOn hc.neg).mul hg)
    (f' := fun t => weight k t * (d t - k t * g t)) ?_ ?_
  · rw [interior_Icc]
    intro t ht
    exact (((primitive_deriv hk ht).fun_neg.exp.fun_mul (hd t ht)).congr_deriv
      (by unfold weight; ring)).hasDerivWithinAt
  · rw [interior_Icc]
    exact fun t ht => mul_nonneg (exp_pos _).le (sub_nonneg.mpr (hle t ht))

-- The tangent bound 1 + u ≤ exp u turns ordering of first integrals into a linear
-- lower bound for the susceptible difference in terms of the mass difference.
private lemma tangent_bound (p q : Course γ σ₀ T x₀ y₀) {t : ℝ} (hq : 0 ≤ q.x t)
    (hμ : firstIntegral σ₀ (q.x t) (q.y t) ≤ firstIntegral σ₀ (p.x t) (p.y t)) :
    q.x t * (σ₀ * (p.mass t - q.mass t) + 1) ≤ p.x t := by
  have h := mul_le_mul_of_nonneg_right hμ (exp_pos (σ₀ * p.mass t)).le
  change q.x t * exp (-(σ₀ * q.mass t)) * _ ≤ p.x t * exp (-(σ₀ * p.mass t)) * _ at h
  rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add, neg_add_cancel, exp_zero, mul_one] at h
  rw [show -(σ₀ * q.mass t) + σ₀ * p.mass t = σ₀ * (p.mass t - q.mass t) by ring] at h
  exact (mul_le_mul_of_nonneg_left (add_one_le_exp _) hq).trans h

private lemma compare_of_firstIntegral (p q : Course γ σ₀ T x₀ y₀) (hγ : 0 < γ)
    (hσ₀ : 0 < σ₀) (hx : 0 < x₀) {b : ℝ} (hb : b ∈ Icc 0 T)
    (hμ : ∀ t ∈ Icc 0 b, firstIntegral σ₀ (q.x t) (q.y t) ≤ firstIntegral σ₀ (p.x t) (p.y t))
    {t : ℝ} (ht : t ∈ Icc 0 b) : q.x t ≤ p.x t ∧ q.mass t ≤ p.mass t := by
  let k s := γ * (σ₀ * q.x s - 1)
  have sub := Icc_subset_Icc (le_refl (0 : ℝ)) hb.2
  have htan := fun s hs => tangent_bound p q (q.xpos hx (sub hs)).le (hμ s hs)
  have mono := weighted_mono (k := k) (g := fun s => p.mass s - q.mass s) hb.1
    ((p.mass_cont.sub q.mass_cont).mono sub)
    (continuousOn_const.mul ((continuousOn_const.mul
      (q.sol.continuousOn_susceptible.mono sub)).sub continuousOn_const))
    (d := fun s => -(γ * p.y s) - -(γ * q.y s)) (fun s hs => by
      have hs' : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le hb.2⟩
      exact (p.mass_deriv hs').sub (q.mass_deriv hs')) (fun s hs => by
      have hh := mul_le_mul_of_nonneg_left (htan s (Ioo_subset_Icc_self hs)) hγ.le
      dsimp [k, Course.mass] at hh ⊢
      linarith)
  have hm := mono ⟨le_rfl, hb.1⟩ ht ht.1
  simp only [Course.mass, p.startX, p.startY, q.startX, q.startY, sub_self, mul_zero] at hm
  have hmass : 0 ≤ p.mass t - q.mass t := nonneg_of_mul_nonneg_right hm (exp_pos _)
  refine ⟨?_, sub_nonneg.mp hmass⟩
  have hp := mul_nonneg (q.xpos hx (sub ht)).le (mul_nonneg hσ₀.le hmass)
  linarith [htan t ht]

private noncomputable def Course.incidence (p : Course γ σ₀ T x₀ y₀) (t : ℝ) :=
  γ * p.σ t * p.x t * p.y t

-- The incidence is bounded by γ σ₀: recovery only removes mass, so both fractions stay in [0,1].
private lemma Course.incidence_int (p : Course γ σ₀ T x₀ y₀) (hT : 0 ≤ T) (hγ : 0 < γ)
    (hx : 0 < x₀) (hy : 0 < y₀) : IntervalIntegrable p.incidence volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  have meas {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) :
      AEStronglyMeasurable f (volume.restrict (Ioc 0 T)) :=
    (hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  apply IntegrableOn.of_bound (C := γ * σ₀) measure_Ioc_lt_top
    (((aestronglyMeasurable_const.mul p.adm.measurable.aestronglyMeasurable).mul
      (meas p.sol.continuousOn_susceptible)).mul (meas p.sol.continuousOn_infected))
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [p.adm.ae_mem_Icc] with t hσ ht
  have hm := Ioc_subset_Icc_self ht
  have hpos := p.xpos hx hm
  have hipos := p.ypos hy hm
  have total := p.sol.add_eq p.adm hT hm
  rw [p.startX, p.startY] at total
  have hi := intervalIntegral.integral_nonneg (μ := volume) ht.1.le fun s hs =>
    (p.ypos hy (Icc_subset_Icc le_rfl ht.2 hs)).le
  have hsum : p.x t + p.y t ≤ 1 := total.le.trans ((sub_le_self _ (mul_nonneg hγ.le hi)).trans
    p.population)
  obtain ⟨hs0, hs1⟩ := hσ hm
  change ‖γ * p.σ t * p.x t * p.y t‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) (by linarith)).trans
    ((mul_le_of_le_one_right (by positivity) (by linarith)).trans
      (mul_le_mul_of_nonneg_left hs1 hγ.le))

private lemma Course.x_antitone (p : Course γ σ₀ T x₀ y₀) (hγ : 0 < γ) (hx : 0 < x₀)
    (hy : 0 < y₀) : AntitoneOn p.x (Icc 0 T) := by
  intro a ha b hb hab
  rw [p.sol.susceptible_eq a ha, p.sol.susceptible_eq b hb]
  apply sub_le_sub_left
  have sub : uIcc 0 b ⊆ uIcc 0 T := by
    rw [uIcc_of_le hb.1, uIcc_of_le (hb.1.trans hb.2)]
    exact Icc_subset_Icc le_rfl hb.2
  apply intervalIntegral.integral_mono_interval le_rfl ha.1 hab (f := p.incidence) _
    ((p.incidence_int (hb.1.trans hb.2) hγ hx hy).mono_set sub)
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [p.adm.ae_mem_Icc] with t ht ht'
  have hmem : t ∈ Icc 0 T := ⟨ht'.1.le, ht'.2.trans hb.2⟩
  exact mul_nonneg (mul_nonneg (mul_nonneg hγ.le (ht hmem).1) (p.xpos hx hmem).le)
    (p.ypos hy hmem).le

private lemma Course.pre_invariant (p : Course γ σ₀ T x₀ y₀) {τ t : ℝ}
    (hσ : p.σ = singleSwitchControl σ₀ τ) (ht : t ∈ Icc 0 T) (hpre : t ≤ τ) :
    firstIntegral σ₀ (p.x t) (p.y t) = firstIntegral σ₀ x₀ y₀ := by
  rw [p.sol.firstIntegral_eq_mul_exp p.adm (ht.1.trans ht.2) ht, p.startX, p.startY]
  have hne : ∀ᵐ s : ℝ, s ≠ τ := by simp [ae_iff]
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_]
  · simp
  filter_upwards [hne] with s hs hsI
  rw [uIoc_of_le ht.1] at hsI
  simp [hσ, singleSwitchControl, lt_of_le_of_ne (hsI.2.trans hpre) hs]

-- Until q's switch its first integral is constant, whereas p's cannot decrease.
private lemma before_switch (p q : Course γ σ₀ T x₀ y₀) (hγ : 0 < γ) (hσ₀ : 0 < σ₀)
    (hx : 0 < x₀) (hy : 0 < y₀) {τ t : ℝ} (hσ : q.σ = singleSwitchControl σ₀ τ)
    (ht : t ∈ Icc 0 T) (hpre : t ≤ τ) : q.x t ≤ p.x t ∧ q.mass t ≤ p.mass t := by
  apply compare_of_firstIntegral p q hγ hσ₀ hx ht _ (right_mem_Icc.mpr ht.1)
  intro s hs
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  rw [q.pre_invariant hσ hsT (hs.2.trans hpre)]
  have hT := ht.1.trans ht.2
  have hm := p.sol.firstIntegral_monotoneOn p.adm hT hγ.le
    (by simpa only [p.startX] using hx.le) (by simpa only [p.startY] using hy)
    (left_mem_Icc.mpr hT) hsT hs.1
  simpa only [p.startX, p.startY] using hm

private lemma Course.ae_x_deriv (p : Course γ σ₀ T x₀ y₀) (hT : 0 ≤ T) (hγ : 0 < γ)
    (hx : 0 < x₀) (hy : 0 < y₀) :
    ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt p.x (-p.incidence t) t := by
  filter_upwards [(p.incidence_int hT hγ hx hy).ae_hasDerivAt_integral] with t ht hmem
  have hd := (ht (by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self hmem) 0 left_mem_uIcc).const_sub
    (p.x 0)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hmem.1 hmem.2] with s hs
  exact p.sol.susceptible_eq s hs

-- The mass determines the infected fraction by differentiation, hence also the susceptible
-- fraction. Positive x and y then recover the control almost everywhere from the incidence.
private lemma controls_eq_of_mass_eq (p q : Course γ σ₀ T x₀ y₀) (hγ : 0 < γ) (hT : 0 ≤ T)
    (hx : 0 < x₀) (hy : 0 < y₀) (hm : EqOn p.mass q.mass (Icc 0 T)) :
    ∀ᵐ t, t ∈ Icc 0 T → p.σ t = q.σ t := by
  have hstate (t : ℝ) (ht : t ∈ Ioo 0 T) : p.x t = q.x t ∧ p.y t = q.y t := by
    have he : q.mass =ᶠ[𝓝 t] p.mass := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using (hm hs).symm
    have hd := ((p.mass_deriv ht).congr_of_eventuallyEq he).unique (q.mass_deriv ht)
    have hy' : p.y t = q.y t := by nlinarith
    have h := hm (Ioo_subset_Icc_self ht)
    dsimp [Course.mass] at h
    exact ⟨by linarith, hy'⟩
  have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  have h1 : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff]
  filter_upwards [p.ae_x_deriv hT hγ hx hy, q.ae_x_deriv hT hγ hx hy, h0, h1]
    with t hp hq h0' h1' ht
  have ht' : t ∈ Ioo 0 T := ⟨lt_of_le_of_ne ht.1 h0'.symm, lt_of_le_of_ne ht.2 h1'⟩
  have he : q.x =ᶠ[𝓝 t] p.x := by
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs using (hstate s hs).1.symm
  have hd := ((hp ht').congr_of_eventuallyEq he).unique (hq ht')
  simp only [Course.incidence, neg_inj, (hstate t ht').1, (hstate t ht').2,
    mul_left_inj' (q.ypos hy ht).ne', mul_left_inj' (q.xpos hx ht).ne', mul_right_inj' hγ.ne'] at hd
  exact hd

private noncomputable def Course.value (p : Course γ σ₀ T x₀ y₀) :=
  finalSusceptible σ₀ (p.x T) (p.y T)

private lemma value_le_iff_of_terminal_x_eq (p q : Course γ σ₀ T x₀ y₀) (hσ₀ : 0 < σ₀)
    (hT : 0 ≤ T) (hx : 0 < x₀) (hy : 0 < y₀) (he : p.x T = q.x T) :
    p.value ≤ q.value ↔ q.mass T ≤ p.mass T := by
  have ht := right_mem_Icc.mpr hT
  rw [Course.value, Course.value, finalSusceptible_le_finalSusceptible_iff hσ₀
    (p.xpos hx ht) (p.ypos hy ht) (q.xpos hx ht) (q.ypos hy ht)]
  change p.x T * exp (-(σ₀ * p.mass T)) ≤ q.x T * exp (-(σ₀ * q.mass T)) ↔ _
  rw [he, mul_le_mul_iff_right₀ (q.xpos hx ht), exp_le_exp, neg_le_neg_iff,
    mul_le_mul_iff_right₀ hσ₀]

-- At a common terminal x, a pointwise smaller susceptible trajectory gives a larger value.
-- Equality at both ends forces the weighted mass difference to vanish on the entire interval.
private lemma compare_matched (p q : Course γ σ₀ T x₀ y₀) (hγ : 0 < γ) (hσ₀ : 0 < σ₀)
    (hT : 0 ≤ T) (hx : 0 < x₀) (hy : 0 < y₀) (he : p.x T = q.x T)
    (hle : ∀ t ∈ Icc 0 T, q.x t ≤ p.x t) :
    p.value ≤ q.value ∧ (p.value = q.value → ∀ᵐ t, t ∈ Icc 0 T → p.σ t = q.σ t) := by
  let w := weight (fun _ => -γ)
  let D t := p.mass t - q.mass t
  have mono : MonotoneOn (fun t => w t * D t) (Icc 0 T) := by
    apply weighted_mono hT (p.mass_cont.sub q.mass_cont) continuousOn_const
      (d := fun t => -(γ * p.y t) - -(γ * q.y t))
      (fun t ht => (p.mass_deriv ht).sub (q.mass_deriv ht))
    intro t ht
    have hh := mul_le_mul_of_nonneg_left (hle t (Ioo_subset_Icc_self ht)) hγ.le
    dsimp [D, Course.mass]
    linarith
  have h0 : w 0 * D 0 = 0 := by simp [D, Course.mass, p.startX, p.startY, q.startX, q.startY]
  have hnn (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ w t * D t := h0 ▸ mono (left_mem_Icc.mpr hT) ht ht.1
  have htm := right_mem_Icc.mpr hT
  have hmass : q.mass T ≤ p.mass T := sub_nonneg.mp
    (nonneg_of_mul_nonneg_right (hnn T htm) (exp_pos _))
  refine ⟨(value_le_iff_of_terminal_x_eq p q hσ₀ hT hx hy he).2 hmass, fun hv => ?_⟩
  have eh := hmass.antisymm ((value_le_iff_of_terminal_x_eq q p hσ₀ hT hx hy he.symm).1 hv.ge)
  apply controls_eq_of_mass_eq p q hγ hT hx hy
  intro t ht
  have ub := mono ht htm ht.2
  change w t * D t ≤ w T * (p.mass T - q.mass T) at ub
  rw [eh, sub_self, mul_zero] at ub
  exact sub_eq_zero.mp ((mul_eq_zero.mp (ub.antisymm (hnn t ht))).resolve_left (exp_pos _).ne')

private lemma exists_switch_course {S I R : ℝ → ℝ} (h : IsSolution (γ * σ₀) γ 1 S I R)
    (hσ₀ : 0 ≤ σ₀) (hS : S 0 = x₀) (hI : I 0 = y₀) (hxy : x₀ + y₀ ≤ 1) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    ∃ q : Course γ σ₀ T x₀ y₀, q.σ = singleSwitchControl σ₀ τ ∧
      (∀ t ∈ Icc 0 τ, q.x t = S t ∧ q.y t = I t) ∧ ∀ t ∈ Icc τ T, q.x t = S τ := by
  obtain ⟨x, y, hsol, hpre, hpost⟩ := exists_isControlledSolution_singleSwitch h hσ₀ hτ
  have hi := hpre 0 (left_mem_Icc.mpr hτ.1)
  exact ⟨⟨_, x, y, isAdmissibleControl_singleSwitchControl hσ₀ T τ, hsol,
    hi.1.trans hS, hi.2.trans hI, hxy⟩, rfl, hpre, fun t ht => (hpost t ht).1⟩

-- Any solution for a single switch agrees with the uncontrolled flow at the switch,
-- not just the particular solution constructed by splicing the two pieces.
private lemma infected_at_switch (p : Course γ σ₀ T x₀ y₀) {S I R : ℝ → ℝ}
    (h : IsSolution (γ * σ₀) γ 1 S I R) (hγ : 0 < γ) (hσ₀ : 0 < σ₀)
    (hx : 0 < x₀) (hy : 0 < y₀) (hS : S 0 = x₀) (hI : I 0 = y₀)
    {τ : ℝ} (hτ : τ ∈ Icc 0 T) (hctrl : p.σ = singleSwitchControl σ₀ τ) : p.y τ = I τ := by
  obtain ⟨q, hq, pre, -⟩ := exists_switch_course h hσ₀.le hS hI p.population hτ
  have h₁ := before_switch p q hγ hσ₀ hx hy hq hτ le_rfl
  have h₂ := before_switch q p hγ hσ₀ hx hy hctrl hτ le_rfl
  rw [← (pre τ (right_mem_Icc.mpr hτ.1)).2]
  dsimp [Course.mass] at h₁ h₂
  grind only

-- Match the terminal susceptible coordinate by the intermediate value theorem on the
-- uncontrolled flow. Before the match use first-integral comparison; afterwards use antitonicity.
private lemma exists_matched_switch (p : Course γ σ₀ T x₀ y₀) {S I R : ℝ → ℝ}
    (h : IsSolution (γ * σ₀) γ 1 S I R) (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (hT : 0 ≤ T)
    (hx : 0 < x₀) (hy : 0 < y₀) (hS : S 0 = x₀) (hI : I 0 = y₀) :
    ∃ τ ∈ Icc 0 T, ∃ q : Course γ σ₀ T x₀ y₀, q.σ = singleSwitchControl σ₀ τ ∧ q.y τ = I τ ∧
      p.value ≤ q.value ∧ (p.value = q.value → ∀ᵐ t, t ∈ Icc 0 T → p.σ t = q.σ t) := by
  have htm := right_mem_Icc.mpr hT
  obtain ⟨u, hu, pre, -⟩ := exists_switch_course h hσ₀.le hS hI p.population htm
  have hlo := (before_switch p u hγ hσ₀ hx hy hu htm le_rfl).1
  rw [(pre T htm).1] at hlo
  have hanti := p.x_antitone hγ hx hy
  have hhi : p.x T ≤ S 0 := (hanti (left_mem_Icc.mpr hT) htm hT).trans_eq (p.startX.trans hS.symm)
  have hcont : ContinuousOn S (Icc 0 T) := fun s hs =>
    (h.hasDerivAt_susceptible s hs.1).continuousAt.continuousWithinAt
  obtain ⟨τ, hτ, hmatch⟩ := intermediate_value_Icc' hT hcont (show p.x T ∈ _ from ⟨hlo, hhi⟩)
  obtain ⟨q, hq, qpre, qpost⟩ := exists_switch_course h hσ₀.le hS hI p.population hτ
  refine ⟨τ, hτ, q, hq, (qpre τ (right_mem_Icc.mpr hτ.1)).2,
    compare_matched p q hγ hσ₀ hT hx hy ((qpost T ⟨hτ.2, le_rfl⟩).trans hmatch).symm ?_⟩
  intro s hs
  rcases le_total s τ with hle | hle
  · exact (before_switch p q hγ hσ₀ hx hy hq hs hle).1
  · rw [qpost s ⟨hle, hs.2⟩, hmatch]
    exact hanti hs htm hs.2

private lemma switch_value (p : Course γ σ₀ T x₀ y₀) {τ : ℝ} (hτ : τ ∈ Icc 0 T)
    (hγ : 0 < γ) (hσ₀ : 0 ≤ σ₀) (hctrl : p.σ = singleSwitchControl σ₀ τ)
    {I : ℝ → ℝ} (hi : p.y τ = I τ) : p.value = finalSusceptibleOfFirstIntegral σ₀
      (firstIntegral σ₀ x₀ y₀ * exp (γ * singleSwitchIntegral σ₀ γ T I τ)) := by
  have sol := p.sol
  rw [hctrl] at sol
  simp only [Course.value, finalSusceptible, sol.firstIntegral_singleSwitch hσ₀ hγ hτ,
    p.startX, p.startY, singleSwitchIntegral, hi]

public section

/-- **Single-switch optimal intervention maximizing final susceptibles** (Ketcheson 2021,
Theorem 3). Let `γ > 0`, `σ₀ > 0`, `T > 0` and an initial state `x₀ > 0`, `y₀ > 0` with
`x₀ + y₀ ≤ 1`. Let `(S, I, R)` be the uncontrolled SIR trajectory `S' = -γ σ₀ S I`,
`I' = γ σ₀ S I - γ I`, `R' = γ I` with `S(0) = x₀`, `I(0) = y₀`, and let `t*` be the switching
time (`IsSwitchingTime`): `t* = 0` if `x₀ ≤ 1 / (σ₀ (1 - e^{-γ T}))`, and otherwise the unique
`t* ∈ (0, T)` with `S(t*) = 1 / (σ₀ (1 - e^{-γ (T - t*)}))`. Let `(x*, y*)` be a controlled
trajectory on `[0, T]` from `(x₀, y₀)` for the single-switch control
`σ*(t) = σ₀` for `t < t*`, `σ*(t) = 0` for `t* ≤ t ≤ T` (`singleSwitchControl`). Then for every
admissible control `σ` (measurable, `0 ≤ σ(t) ≤ σ₀` for a.e. `t ∈ [0, T]`) and every controlled
trajectory `(x, y)` on `[0, T]` from `(x₀, y₀)` for `σ`:

* `x∞(x(T), y(T)) ≤ x∞(x*(T), y*(T))`, where `x∞(x, y) = -(1/σ₀) W₀(-σ₀ x e^{-σ₀ (x + y)})` is
  the final susceptible fraction (`finalSusceptible`) reached when the epidemic runs on with
  `σ = σ₀` after `T`;
* if equality holds, then `σ(t) = σ*(t)` for almost every `t ∈ [0, T]`.

Source: Ketcheson, J. Math. Biol. 83 (2021) 7, Section 3, Theorem 3, Eqs. (15) and (20)–(22). -/
theorem singleSwitchControl_isUniqueOptimal {γ σ₀ T x₀ y₀ tstar : ℝ}
    {S I R xs ys σ x y : ℝ → ℝ} (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (hT : 0 < T) (hx₀ : 0 < x₀)
    (hy₀ : 0 < y₀) (hxy : x₀ + y₀ ≤ 1) (h : IsSolution (γ * σ₀) γ 1 S I R) (hS : S 0 = x₀)
    (hI : I 0 = y₀) (ht : IsSwitchingTime σ₀ γ T S tstar)
    (hs : IsControlledSolution γ T (singleSwitchControl σ₀ tstar) xs ys) (hxs : xs 0 = x₀)
    (hys : ys 0 = y₀) (hσ : IsAdmissibleControl σ₀ T σ) (hc : IsControlledSolution γ T σ x y)
    (hx : x 0 = x₀) (hy : y 0 = y₀) :
    finalSusceptible σ₀ (x T) (y T) ≤ finalSusceptible σ₀ (xs T) (ys T) ∧
      (finalSusceptible σ₀ (x T) (y T) = finalSusceptible σ₀ (xs T) (ys T) →
        ∀ᵐ t, t ∈ Icc 0 T → σ t = singleSwitchControl σ₀ tstar t) := by
  let p : Course γ σ₀ T x₀ y₀ := ⟨σ, x, y, hσ, hc, hx, hy, hxy⟩
  let s : Course γ σ₀ T x₀ y₀ := ⟨_, xs, ys, isAdmissibleControl_singleSwitchControl hσ₀.le T tstar,
    hs, hxs, hys, hxy⟩
  have htm : tstar ∈ Icc 0 T := by
    rcases ht with ⟨-, rfl⟩ | ⟨-, hmem, -⟩
    · exact left_mem_Icc.mpr hT.le
    · exact Ioo_subset_Icc_self hmem
  have hi := infected_at_switch s h hγ hσ₀ hx₀ hy₀ hS hI htm rfl
  obtain ⟨τ, hτ, q, hq, hqi, hpq, heq⟩ := exists_matched_switch p h hγ hσ₀ hT.le hx₀ hy₀ hS hI
  by_cases he : τ = tstar
  · subst τ
    have hv : q.value = s.value := (switch_value q htm hγ hσ₀.le hq hqi).trans
      (switch_value s htm hγ hσ₀.le rfl hi).symm
    refine ⟨hpq.trans_eq hv, fun he => ?_⟩
    simpa only [hq] using heq (he.trans hv.symm)
  · have hsol := q.sol
    rw [hq] at hsol
    have hlt : q.value < s.value := finalSusceptible_singleSwitch_lt h hγ hσ₀ hT
      (hS.trans_gt hx₀) (hI.trans_gt hy₀) ht hs (hxs.trans hS.symm) (hys.trans hI.symm) hi
      hsol (q.startX.trans hS.symm) (q.startY.trans hI.symm) hqi hτ he
    exact ⟨(hpq.trans_lt hlt).le, fun eq => ((hpq.trans_lt hlt).ne eq).elim⟩

end

end WantedExt.Biology.Epidemiology.SIRSingleSwitchInterventionWanted
