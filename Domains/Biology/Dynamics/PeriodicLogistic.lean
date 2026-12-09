/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The periodic logistic equation

`WantedExt.Biology.PeriodicLogisticWanted.IsForwardSolution` describes forward solutions of
`ρ' = ρ (a - ρ)`.

## Main results

* `WantedExt.Biology.PeriodicLogisticWanted.periodic_logistic`: for a positive period and a
  continuous periodic growth rate, positive mean gives a unique positive periodic solution,
  its integral formula, forward attraction and its time average; nonpositive mean gives
  extinction of every nonnegative forward solution.

## References

S. Figueroa Iglesias and S. Mirrahimi, "Long time evolutionary dynamics of
phenotypically structured populations in time-periodic environments", SIAM Journal on
Mathematical Analysis (2018), Section 1.3 (Propositions 1–2 and Theorem 4), Section 1.4
and Section 2, https://doi.org/10.1137/18M1175185.
-/

@[expose] public section

namespace WantedExt.Biology.PeriodicLogisticWanted

open Filter Set
open scoped Topology

/-- A solution of `ρ' = ρ (a - ρ)` on the forward time interval `[0, ∞)`. -/
def IsForwardSolution (a ρ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt ρ (ρ t * (a t - ρ t)) (Ici 0) t

private noncomputable def primitive (a : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, a s

private noncomputable def factor (a : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp (primitive a t)

private noncomputable def accumulated (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, factor a s

private theorem primitive_deriv (a : ℝ → ℝ) (ha : Continuous a) (t : ℝ) :
    HasDerivAt (primitive a) (a t) t :=
  intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
    ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt

private theorem factor_deriv (a : ℝ → ℝ) (ha : Continuous a) (t : ℝ) :
    HasDerivAt (factor a) (factor a t * a t) t := (primitive_deriv a ha t).exp

private theorem factor_continuous (a : ℝ → ℝ) (ha : Continuous a) : Continuous (factor a) :=
  continuous_iff_continuousAt.mpr fun t => (factor_deriv a ha t).continuousAt

private theorem accumulated_deriv (a : ℝ → ℝ) (ha : Continuous a) (t : ℝ) :
    HasDerivAt (accumulated a) (factor a t) t :=
  intervalIntegral.integral_hasDerivAt_right ((factor_continuous a ha).intervalIntegrable _ _)
    (factor_continuous a ha).stronglyMeasurable.stronglyMeasurableAtFilter
    (factor_continuous a ha).continuousAt

private theorem primitive_shift (a : ℝ → ℝ) (ha : Continuous a) (T : ℝ)
    (hp : Function.Periodic a T) (t : ℝ) :
    primitive a (t + T) = primitive a t + primitive a T := by
  simpa [primitive] using hp.intervalIntegral_add_eq_add 0 t ha.intervalIntegrable

private theorem factor_shift (a : ℝ → ℝ) (ha : Continuous a) (T : ℝ)
    (hp : Function.Periodic a T) (t : ℝ) :
    factor a (t + T) = factor a t * factor a T := by
  simp only [factor, primitive_shift a ha T hp t, Real.exp_add]

private theorem accumulated_shift (a : ℝ → ℝ) (ha : Continuous a) (T : ℝ)
    (hp : Function.Periodic a T) (t : ℝ) :
    accumulated a (t + T) = accumulated a T + factor a T * accumulated a t := by
  have hi : ∀ x y, IntervalIntegrable (factor a) MeasureTheory.volume x y :=
    (factor_continuous a ha).intervalIntegrable
  rw [accumulated, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 T) (hi T (t + T))]
  have hc := intervalIntegral.integral_comp_add_right (a := 0) (b := t) (factor a) T
  simp only [zero_add] at hc
  rw [← hc]
  simp only [factor_shift a ha T hp]
  rw [intervalIntegral.integral_mul_const]
  simp only [accumulated, mul_comm]

private theorem accumulated_nonneg (a : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ accumulated a t :=
  intervalIntegral.integral_nonneg_of_forall ht fun _ => (Real.exp_pos _).le

private theorem accumulated_pos (a : ℝ → ℝ) (ha : Continuous a) (T : ℝ) (hT : 0 < T) :
    0 < accumulated a T := by
  apply intervalIntegral.integral_pos hT (factor_continuous a ha).continuousOn
  · exact fun s _ => (Real.exp_pos _).le
  · exact ⟨0, ⟨le_rfl, hT.le⟩, Real.exp_pos _⟩

private theorem quotient_deriv (a : ℝ → ℝ) (ha : Continuous a) (c t : ℝ)
    (hd : c + accumulated a t ≠ 0) :
    HasDerivAt (fun s => factor a s / (c + accumulated a s))
      ((factor a t / (c + accumulated a t)) *
        (a t - factor a t / (c + accumulated a t))) t := by
  refine ((factor_deriv a ha t).div ((accumulated_deriv a ha t).const_add c) hd).congr_deriv ?_
  field_simp

private theorem reciprocal_identity (a ρ : ℝ → ℝ) (ha : Continuous a)
    (hpos : ∀ t, 0 < ρ t)
    (hρ : ∀ t, HasDerivAt ρ (ρ t * (a t - ρ t)) t) (t : ℝ) :
    factor a t / ρ t = 1 / ρ 0 + accumulated a t := by
  let f := fun s => factor a s / ρ s - accumulated a s
  have hd : ∀ s, HasDerivAt f 0 s := by
    intro s
    refine (((factor_deriv a ha s).div (hρ s) (hpos s).ne').sub
      (accumulated_deriv a ha s)).congr_deriv ?_
    field_simp [(hpos s).ne']
    ring
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  have hzero : f 0 = 1 / ρ 0 := by simp [f, factor, primitive, accumulated]
  change factor a t / ρ t - accumulated a t = f 0 at h
  rw [hzero] at h
  linarith

private theorem forward_agree (a f g : ℝ → ℝ) (ha : Continuous a)
    (hf : IsForwardSolution a f) (hg : IsForwardSolution a g) (h0 : f 0 = g 0) :
    EqOn f g (Ici 0) := by
  have hcf : ContinuousOn f (Ici 0) := fun t ht => (hf t ht).continuousWithinAt
  have hcg : ContinuousOn g (Ici 0) := fun t ht => (hg t ht).continuousWithinAt
  let b := fun t => f (max t 0) + g (max t 0) - a t
  have hb : Continuous b :=
    ((hcf.comp_continuous (continuous_id.max continuous_const)
      (fun t => le_max_right t 0)).add
      (hcg.comp_continuous (continuous_id.max continuous_const)
        (fun t => le_max_right t 0))).sub ha
  let w := fun t => factor b t * (f t - g t)
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w 0 (Ici 0) t := by
    intro t ht
    refine ((factor_deriv b hb t).hasDerivWithinAt.mul
      ((hf t ht).sub (hg t ht))).congr_deriv ?_
    dsimp [b]
    rw [max_eq_left ht]
    ring
  intro t ht
  have heq := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun s hs => (hd s hs).differentiableWithinAt)
    (fun s hs => by
      simpa using (hd s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs))
    ht (mem_Ici.mpr le_rfl)
  have hw0 : w 0 = 0 := by simp [w, h0]
  rw [hw0] at heq
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (Real.exp_ne_zero _))

private theorem forward_formula (a ρ : ℝ → ℝ) (ha : Continuous a)
    (hρ : IsForwardSolution a ρ) (h0 : 0 < ρ 0) (t : ℝ) (ht : 0 ≤ t) :
    ρ t = factor a t / (1 / ρ 0 + accumulated a t) := by
  let g := fun s => factor a s / (1 / ρ 0 + accumulated a s)
  have hg : IsForwardSolution a g := by
    intro s hs
    exact (quotient_deriv a ha (1 / ρ 0) s
      (add_pos_of_pos_of_nonneg (one_div_pos.mpr h0)
        (accumulated_nonneg a s hs)).ne').hasDerivWithinAt
  apply forward_agree a ρ g ha hρ hg ?_ ht
  simp [g, factor, primitive, accumulated]

private theorem forward_zero (a ρ : ℝ → ℝ) (ha : Continuous a)
    (hρ : IsForwardSolution a ρ) (h0 : ρ 0 = 0) : EqOn ρ (fun _ => 0) (Ici 0) := by
  apply forward_agree a ρ (fun _ => 0) ha hρ ?_ h0
  intro t ht
  simpa using (hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ))

private theorem extinction (a : ℝ → ℝ) (T : ℝ) (hT : 0 < T)
    (ha : Continuous a) (hp : Function.Periodic a T) (hI : primitive a T ≤ 0)
    (ρ : ℝ → ℝ) (hρ : IsForwardSolution a ρ) (hn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ ρ t) :
    Tendsto ρ atTop (𝓝 (0 : ℝ)) := by
  have h0 := hn 0 (mem_Ici.mpr le_rfl)
  rcases h0.eq_or_lt with h0 | h0
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (forward_zero a ρ ha hρ h0.symm ht).symm
  let c := 1 / ρ 0
  have hc : 0 < c := one_div_pos.mpr h0
  have hform := forward_formula a ρ ha hρ h0
  rcases hI.lt_or_eq with hI | hI
  · have hneg : 0 < ∫ s in (0 : ℝ)..T, -a s := by
      rw [intervalIntegral.integral_neg]
      exact neg_pos.mpr hI
    have hpn : Function.Periodic (fun t => -a t) T := fun t => congrArg Neg.neg (hp t)
    have he : Tendsto (factor a) atTop (𝓝 (0 : ℝ)) := by
      convert Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hpn.tendsto_atTop_intervalIntegral_of_pos hneg hT) using 1
      funext t
      simp [factor, primitive, intervalIntegral.integral_neg]
    have hec : Tendsto (fun t => factor a t / c) atTop (𝓝 (0 : ℝ)) := by
      simpa using he.div_const c
    apply squeeze_zero' ?_ ?_ hec
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hn t ht
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [hform t ht]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le hc
        (le_add_of_nonneg_right (accumulated_nonneg a t ht))
  · have hep : Function.Periodic (factor a) T := by
      intro t
      rw [factor_shift a ha T hp t]
      simp [factor, hI]
    obtain ⟨M, hM⟩ := (hep.compact_of_continuous hT.ne' (factor_continuous a ha)).bddAbove
    have hB : Tendsto (accumulated a) atTop atTop :=
      hep.tendsto_atTop_intervalIntegral_of_pos'
        ((factor_continuous a ha).intervalIntegrable 0 T) (fun t => Real.exp_pos _) hT
    have hi : Tendsto (fun t => M / (c + accumulated a t)) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := M)).div_atTop (atTop.tendsto_atTop_add_const_left c hB)
    apply squeeze_zero' ?_ ?_ hi
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hn t ht
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [hform t ht]
      exact div_le_div_of_nonneg_right (hM (mem_range_self t))
        (add_pos_of_pos_of_nonneg hc (accumulated_nonneg a t ht)).le

private theorem positive_periodic (a : ℝ → ℝ) (T : ℝ) (hT : 0 < T)
    (ha : Continuous a) (hp : Function.Periodic a T) (hI : 0 < primitive a T) :
    ∃ C : ℝ, 0 < C ∧
      (∀ t, 0 < C + accumulated a t) ∧
      Function.Periodic (fun t => factor a t / (C + accumulated a t)) T ∧
      (∀ t, factor a t / (C + accumulated a t) =
        (1 - Real.exp (-(∫ s in (0 : ℝ)..T, a s))) /
          (∫ s in t..(t + T), Real.exp (-(∫ θ in s..(t + T), a θ)))) ∧
      (factor a T - 1) * C = accumulated a T := by
  let q := factor a T
  have hq : 0 < q - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hI)
  let C := accumulated a T / (q - 1)
  have hC : (q - 1) * C = accumulated a T := mul_div_cancel₀ _ hq.ne'
  have hi : ∀ x y, IntervalIntegrable (factor a) MeasureTheory.volume x y :=
    (factor_continuous a ha).intervalIntegrable
  have hid : ∀ t, (q - 1) * (C + accumulated a t) = ∫ s in t..t + T, factor a s := by
    intro t
    have hj := intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t (t + T))
    change accumulated a t + (∫ s in t..t + T, factor a s) = accumulated a (t + T) at hj
    rw [accumulated_shift a ha T hp t] at hj
    rw [mul_add, hC]
    dsimp [q] at *
    linarith
  have hd : ∀ t, 0 < C + accumulated a t := by
    intro t
    have hpos : 0 < ∫ s in t..t + T, factor a s := by
      apply intervalIntegral.integral_pos (by linarith) (factor_continuous a ha).continuousOn
      · exact fun s _ => (Real.exp_pos _).le
      · exact ⟨t, ⟨le_rfl, by linarith⟩, Real.exp_pos _⟩
    rw [← hid t] at hpos
    exact pos_of_mul_pos_right hpos hq.le
  refine ⟨C, div_pos (accumulated_pos a ha T hT) hq, hd, ?_, ?_, hC⟩
  · intro t
    change factor a (t + T) / (C + accumulated a (t + T)) = factor a t / (C + accumulated a t)
    have hdshift : C + accumulated a (t + T) = q * (C + accumulated a t) := by
      rw [accumulated_shift a ha T hp t]
      dsimp [q] at *
      nlinarith [hC]
    rw [factor_shift a ha T hp t, hdshift]
    dsimp [q]
    rw [mul_comm (factor a T)]
    exact mul_div_mul_right _ _ (Real.exp_ne_zero _)
  · intro t
    have hint : ∀ s, ∫ θ in s..(t + T), a θ = primitive a (t + T) - primitive a s := by
      intro s
      have h := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (ha.intervalIntegrable 0 s) (ha.intervalIntegrable s (t + T))
      change primitive a s + (∫ θ in s..(t + T), a θ) = primitive a (t + T) at h
      linarith
    have hden : (∫ s in t..(t + T), Real.exp (-(∫ θ in s..(t + T), a θ))) =
        (∫ s in t..(t + T), factor a s) / factor a (t + T) := by
      rw [← intervalIntegral.integral_div]
      apply intervalIntegral.integral_congr
      intro s _
      change Real.exp (-(∫ θ in s..(t + T), a θ)) = factor a s / factor a (t + T)
      rw [hint s, neg_sub, Real.exp_sub]
      rfl
    rw [hden, ← hid t, factor_shift a ha T hp t]
    change factor a t / (C + accumulated a t) =
      (1 - Real.exp (-primitive a T)) /
        ((q - 1) * (C + accumulated a t) / (factor a t * q))
    rw [Real.exp_neg]
    change factor a t / (C + accumulated a t) =
      (1 - q⁻¹) / ((q - 1) * (C + accumulated a t) / (factor a t * q))
    have hqn : q ≠ 0 := Real.exp_ne_zero _
    field_simp [hq.ne', (hd t).ne', Real.exp_ne_zero (primitive a t), hqn]

/-- For a positive period `T` and continuous `T`-periodic growth rate `a`, a positive
mean growth rate gives a unique positive `T`-periodic logistic solution, with the displayed
integral formula. It attracts every forward solution with positive initial value, and its
time average equals the mean growth rate. For nonpositive mean growth rate, including zero,
every nonnegative forward solution tends to zero.

Source: S. Figueroa Iglesias and S. Mirrahimi, "Long time evolutionary dynamics of
phenotypically structured populations in time-periodic environments", SIAM Journal on
Mathematical Analysis (2018), Section 1.3 (Propositions 1–2 and Theorem 4), Section 1.4
and Section 2, https://doi.org/10.1137/18M1175185. -/
public theorem periodic_logistic (a : ℝ → ℝ) (T : ℝ) (hT : 0 < T)
    (ha : Continuous a) (hperiod : Function.Periodic a T) :
    let mean := (1 / T) * ∫ s in (0 : ℝ)..T, a s
    (0 < mean →
      ∃ ρPeriodic : ℝ → ℝ,
        (∀ t, 0 < ρPeriodic t) ∧
        Function.Periodic ρPeriodic T ∧
        (∀ t, HasDerivAt ρPeriodic (ρPeriodic t * (a t - ρPeriodic t)) t) ∧
        (∀ t, ρPeriodic t =
          (1 - Real.exp (-(∫ s in (0 : ℝ)..T, a s))) /
            (∫ s in t..(t + T), Real.exp (-(∫ θ in s..(t + T), a θ)))) ∧
        (∀ ρ : ℝ → ℝ,
          (∀ t, 0 < ρ t) →
          Function.Periodic ρ T →
          (∀ t, HasDerivAt ρ (ρ t * (a t - ρ t)) t) →
          ρ = ρPeriodic) ∧
        (∀ ρ : ℝ → ℝ, IsForwardSolution a ρ → 0 < ρ 0 →
          Tendsto (fun t => |ρ t - ρPeriodic t|) atTop (𝓝 (0 : ℝ))) ∧
        (1 / T) * (∫ t in (0 : ℝ)..T, ρPeriodic t) = mean) ∧
    (mean ≤ 0 →
      ∀ ρ : ℝ → ℝ, IsForwardSolution a ρ →
        (∀ t ∈ Ici (0 : ℝ), 0 ≤ ρ t) →
        Tendsto ρ atTop (𝓝 (0 : ℝ)))
    := by
  dsimp only
  constructor
  · intro hmean
    have hI : 0 < primitive a T :=
      pos_of_mul_pos_right hmean (one_div_pos.mpr hT).le
    obtain ⟨C, hC, hden, hper, hformula, hCeq⟩ := positive_periodic a T hT ha hperiod hI
    let r := fun t => factor a t / (C + accumulated a t)
    have hpos : ∀ t, 0 < r t := fun t => div_pos (Real.exp_pos _) (hden t)
    have hr : ∀ t, HasDerivAt r (r t * (a t - r t)) t :=
      fun t => quotient_deriv a ha C t (hden t).ne'
    have hrc : Continuous r := continuous_iff_continuousAt.mpr fun t => (hr t).continuousAt
    refine ⟨r, hpos, hper, hr, hformula, ?_, ?_, ?_⟩
    · intro ρ hρpos hρper hρderiv
      have hq : factor a T - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hI)).ne'
      have hρT : ρ T = ρ 0 := by simpa using hρper 0
      have hboundary : (factor a T - 1) * (1 / ρ 0) = accumulated a T := by
        have h := reciprocal_identity a ρ ha hρpos hρderiv T
        rw [hρT, div_eq_mul_inv, one_div] at h
        rw [one_div]
        nlinarith
      have hc : 1 / ρ 0 = C := mul_left_cancel₀ hq (hboundary.trans hCeq.symm)
      funext t
      change ρ t = factor a t / (C + accumulated a t)
      apply (eq_div_iff (hden t).ne').mpr
      have h := reciprocal_identity a ρ ha hρpos hρderiv t
      rw [hc] at h
      have h' := (div_eq_iff (hρpos t).ne').mp h
      nlinarith
    · intro ρ hρ h0
      obtain ⟨M, hM⟩ := (hper.compact_of_continuous hT.ne' hrc).bddAbove
      have hMp : 0 < M := (hpos 0).trans_le (hM (mem_range_self 0))
      have hE : Tendsto (factor a) atTop atTop :=
        Real.tendsto_exp_atTop.comp (hperiod.tendsto_atTop_intervalIntegral_of_pos hI hT)
      have hD : Tendsto (fun t => C + accumulated a t) atTop atTop := by
        apply tendsto_atTop_mono (fun t => ?_) (hE.atTop_div_const hMp)
        apply (div_le_iff₀ hMp).mpr
        have hm := (div_le_iff₀ (hden t)).mp (hM (mem_range_self t))
        nlinarith
      have hB : Tendsto (accumulated a) atTop atTop := by
        simpa using atTop.tendsto_atTop_add_const_left (-C) hD
      let c := 1 / ρ 0
      have hc : 0 < c := one_div_pos.mpr h0
      have hlim : Tendsto (fun t => M * |C - c| / (c + accumulated a t)) atTop
          (𝓝 (0 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := M * |C - c|)).div_atTop
          (atTop.tendsto_atTop_add_const_left c hB)
      apply squeeze_zero' (Eventually.of_forall fun t => abs_nonneg _) ?_ hlim
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hdc := add_pos_of_pos_of_nonneg hc (accumulated_nonneg a t ht)
      have heq : ρ t - r t = r t * (C - c) / (c + accumulated a t) := by
        rw [forward_formula a ρ ha hρ h0 t ht]
        change factor a t / (c + accumulated a t) - factor a t / (C + accumulated a t) =
          factor a t / (C + accumulated a t) * (C - c) / (c + accumulated a t)
        field_simp [(hden t).ne', hdc.ne']
        ring
      rw [heq, abs_div, abs_mul, abs_of_pos (hpos t), abs_of_pos hdc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hM (mem_range_self t)) (abs_nonneg _)) hdc.le
    · have hlog : ∀ t, HasDerivAt (fun s => Real.log (r s)) (a t - r t) t := by
        intro t
        refine ((hr t).log (hpos t).ne').congr_deriv ?_
        field_simp [(hpos t).ne']
      have hi : (∫ t in (0 : ℝ)..T, a t - r t) = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hlog t)
          ((ha.sub hrc).intervalIntegrable 0 T)]
        have hper0 : r T = r 0 := by simpa using hper 0
        rw [hper0, sub_self]
      rw [intervalIntegral.integral_sub (ha.intervalIntegrable 0 T)
        (hrc.intervalIntegrable 0 T)] at hi
      exact congrArg ((1 / T) * ·) (sub_eq_zero.mp hi).symm
  · intro hmean ρ hρ hn
    apply extinction a T hT ha hperiod ?_ ρ hρ hn
    apply nonpos_of_mul_nonpos_left (a := primitive a T) (b := 1 / T) ?_ (one_div_pos.mpr hT)
    simpa [primitive, mul_comm] using hmean

end WantedExt.Biology.PeriodicLogisticWanted
