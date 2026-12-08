/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PulseVaccinationLogisticSI
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Logic.Function.Iterate
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Basic

/-!
# Convergence to the endemic equilibrium without vaccination

For `A, β₀, σ + g, T > 0`, `S_c < A` and `p = 0`, the pulse-vaccinated SI model is the
autonomous system of Eq. (7) of Maurício de Carvalho and Rodrigues (2024), and every solution
that is nonnegative on `[0, ∞)` with `S(0) > 0` and `I(0) > 0` tends to the endemic equilibrium
`(S_c, (A - S_c) / β₀)` (Theorem A (5), `tendsto_endemic_of_p_eq_zero`). The proof uses the
classical Volterra
Lyapunov function `V(S, I) = (S - S_c log S) + (I - I* log I)` with `V' = -(S - S_c)²`:
since the pulses are trivial for `p = 0`, solutions are continuous on `[0, ∞)` and smooth
off the countable pulse set, so the fundamental theorem of calculus off a countable set
gives the Lyapunov decrease, a Barbalat-type argument gives `S → S_c`, and the sum
`J = S + I` then forces `I → I*`.

## References

* J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
  dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.3, Eq. (7), and
  Section 3.4, Theorem A (5).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory
open Domains.Biology.Epidemiology.PulseVaccinationLogisticSI

namespace Domains.Biology.Epidemiology.PulseVaccinationLogisticSITendstoEndemicOfPEqZero

/-- Every nonnegative time lies in some pulse interval. -/
private theorem mem_Ico_floor (T : ℝ) (hT : 0 < T) {t : ℝ} (ht : 0 ≤ t) :
    t ∈ Ico ((⌊t / T⌋₊ : ℝ) * T) ((⌊t / T⌋₊ + 1) * T) := by
  constructor
  · have := Nat.floor_le (div_nonneg ht hT.le)
    rwa [le_div_iff₀ hT] at this
  · have := Nat.lt_floor_add_one (t / T)
    rwa [div_lt_iff₀ hT] at this

/-- A positive time outside the pulse set lies strictly inside some pulse interval. -/
private theorem exists_mem_Ioo_of_not_pulse (T : ℝ) (hT : 0 < T) {t : ℝ} (ht : 0 < t)
    (hp : t ∉ range (fun n : ℕ => (n : ℝ) * T)) :
    ∃ n : ℕ, t ∈ Ioo ((n : ℝ) * T) ((n + 1) * T) := by
  refine ⟨⌊t / T⌋₊, ?_, (mem_Ico_floor T hT ht.le).2⟩
  rcases eq_or_lt_of_le (mem_Ico_floor T hT ht.le).1 with h0 | h0
  · exact (hp ⟨⌊t / T⌋₊, h0⟩).elim
  · exact h0

/-- With `p = 0` the susceptibles are continuous on `[0, ∞)`. -/
private theorem contOn_S (P : Params) {T : ℝ} (hT : 0 < T) {S I : ℝ → ℝ}
    (h : P.IsSolution T 0 S I) : ContinuousOn S (Ici 0) := by
  intro t ht
  simp only [mem_Ici] at ht
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simpa using h.right_S 0
  · by_cases hp : t ∈ range (fun n : ℕ => (n : ℝ) * T)
    · obtain ⟨n, hn⟩ := hp
      subst hn
      have hnpos : n ≠ 0 := by
        rintro rfl
        simp at hpos
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnpos
      obtain ⟨L, hL, hS⟩ := h.pulse_S m
      simp only [sub_zero, one_mul] at hS
      push_cast at hS ⊢
      rw [← hS] at hL
      have hleft : ContinuousWithinAt S (Iic (((m : ℝ) + 1) * T)) (((m : ℝ) + 1) * T) :=
        continuousWithinAt_Iio_iff_Iic.1 hL
      have hright := h.right_S (m + 1)
      push_cast at hright
      have hunion := hleft.union hright
      rw [Iic_union_Ici, continuousWithinAt_univ] at hunion
      exact hunion.continuousWithinAt
    · obtain ⟨n, hn⟩ := exists_mem_Ioo_of_not_pulse T hT hpos hp
      exact (h.hasDerivAt_S n t hn).continuousAt.continuousWithinAt

/-- With `p = 0` the infected are continuous on `[0, ∞)`. -/
private theorem contOn_I (P : Params) {T : ℝ} (hT : 0 < T) {S I : ℝ → ℝ}
    (h : P.IsSolution T 0 S I) : ContinuousOn I (Ici 0) := by
  intro t ht
  simp only [mem_Ici] at ht
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simpa using h.right_I 0
  · by_cases hp : t ∈ range (fun n : ℕ => (n : ℝ) * T)
    · obtain ⟨n, hn⟩ := hp
      subst hn
      have hnpos : n ≠ 0 := by
        rintro rfl
        simp at hpos
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnpos
      have hL := h.pulse_I m
      push_cast at hL ⊢
      have hleft : ContinuousWithinAt I (Iic (((m : ℝ) + 1) * T)) (((m : ℝ) + 1) * T) :=
        continuousWithinAt_Iio_iff_Iic.1 hL
      have hright := h.right_I (m + 1)
      push_cast at hright
      have hunion := hleft.union hright
      rw [Iic_union_Ici, continuousWithinAt_univ] at hunion
      exact hunion.continuousWithinAt
    · obtain ⟨n, hn⟩ := exists_mem_Ioo_of_not_pulse T hT hpos hp
      exact (h.hasDerivAt_I n t hn).continuousAt.continuousWithinAt

/-- Solution formula for scalar linear equations `x' = a x` on an interval. -/
private theorem linear_eq {x a : ℝ → ℝ} {l r : ℝ} (hlr : l < r)
    (ha : ContinuousOn a (Icc l r)) (hx : ContinuousOn x (Icc l r))
    (hd : ∀ t ∈ Ioo l r, HasDerivAt x (a t * x t) t) {t : ℝ} (ht : t ∈ Icc l r) :
    x t = x l * exp (∫ s in l..t, a s) := by
  have hai : ∀ u ∈ Icc l r, IntervalIntegrable a volume l u := fun u hu =>
    (ha.mono (Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu.1
  have hFc : ContinuousOn (fun u => ∫ s in l..u, a s) (Icc l r) := by
    have hInt : IntegrableOn a (uIcc l r) volume := by
      rw [uIcc_of_le hlr.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hlr.le).1
        (hai r ⟨hlr.le, le_rfl⟩)
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := a) (a := l)
      (b := r) hInt
    rwa [uIcc_of_le hlr.le] at this
  have hFd : ∀ u ∈ Ioo l r, HasDerivAt (fun u => ∫ s in l..u, a s) (a u) u := by
    intro u hu
    have hmem : u ∈ Icc l r := ⟨hu.1.le, hu.2.le⟩
    have hcu : ContinuousAt a u := (ha u hmem).continuousAt (Icc_mem_nhds hu.1 hu.2)
    exact intervalIntegral.integral_hasDerivAt_right (hai u hmem)
      ((ha.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu) hcu
  set F : ℝ → ℝ := fun u => ∫ s in l..u, a s with hF
  set g : ℝ → ℝ := fun u => x u * exp (-F u) with hg
  have hFl : F l = 0 := by simp [hF]
  have hgd : ∀ u ∈ Ioo l r, HasDerivAt g 0 u := by
    intro u hu
    have hmul := (hd u hu).mul ((hFd u hu).neg.exp)
    rw [hg]
    convert hmul using 1
    ring
  have hconst : ∀ u ∈ Ioo l r, g u = g l := by
    intro u hu
    have h1 : ∀ v ∈ Ioo l r, g v = g u :=
      fun v hv => isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun w hw => (hgd w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => (hgd w hw).deriv) hv hu
    have hlim : Tendsto g (𝓝[>] l) (𝓝 (g u)) :=
      tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hlr)
        fun v hv => (h1 v hv).symm)
    have hcont : ContinuousWithinAt g (Ioi l) l := by
      have hx0 : ContinuousWithinAt x (Ici l) l :=
        (hx l ⟨le_rfl, hlr.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hlr)
      have hF0 : ContinuousWithinAt F (Ici l) l :=
        (hFc l ⟨le_rfl, hlr.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hlr)
      exact (hx0.mul hF0.neg.rexp).mono Ioi_subset_Ici_self
    exact tendsto_nhds_unique hlim hcont.tendsto
  have hform : ∀ u ∈ Ioo l r, x u = x l * exp (F u) := by
    intro u hu
    have h2 := hconst u hu
    simp only [hg] at h2
    rw [hFl] at h2
    simp only [neg_zero, exp_zero, mul_one] at h2
    have he : exp (-F u) ≠ 0 := (exp_pos _).ne'
    have h3 : x u * exp (-F u) * exp (F u) = x l * exp (F u) := by rw [h2]
    rwa [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at h3
  rcases eq_or_lt_of_le ht.1 with hl | hl
  · rw [← hl]
    simp
  · rcases eq_or_lt_of_le ht.2 with hr | hr
    · rw [hr]
      have hlim : Tendsto x (𝓝[<] r) (𝓝 (x l * exp (F r))) := by
        have hFcont : ContinuousWithinAt (fun u => x l * exp (F u)) (Iio r) r := by
          have hFr : ContinuousWithinAt F (Iic r) r :=
            (hFc r ⟨hlr.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hlr)
          exact (continuousWithinAt_const.mul hFr.rexp).mono Iio_subset_Iic_self
        refine hFcont.tendsto.congr' ?_
        exact Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hlr)
          fun u hu => (hform u hu).symm
      have hxcont : Tendsto x (𝓝[<] r) (𝓝 (x r)) :=
        ((hx r ⟨hlr.le, le_rfl⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsLE hlr)).tendsto.mono_left (nhdsWithin_mono r Iio_subset_Iic_self)
      have := tendsto_nhds_unique hlim hxcont
      rw [this]
    · exact hform t ⟨hl, hr⟩

/-- The susceptibles stay positive. -/
private theorem pos_S (P : Params) {T : ℝ} (hT : 0 < T) {S I : ℝ → ℝ}
    (h : P.IsSolution T 0 S I) (hS0 : 0 < S 0) {t : ℝ} (ht : 0 ≤ t) : 0 < S t := by
  have hSc := contOn_S P hT h
  have hIc := contOn_I P hT h
  have hstep : ∀ n : ℕ, 0 < S (n * T) →
      ∀ u ∈ Icc ((n : ℝ) * T) ((n + 1) * T), 0 < S u := by
    intro n hn u hu
    have hnl : (n : ℝ) * T < (n + 1) * T := by nlinarith
    have hsub : Icc ((n : ℝ) * T) ((n + 1) * T) ⊆ Ici 0 := by
      intro y hy
      simp only [mem_Ici]
      exact (by positivity : (0 : ℝ) ≤ (n : ℝ) * T).trans hy.1
    have hScn := hSc.mono hsub
    have hIcn := hIc.mono hsub
    have ha : ContinuousOn (fun t => P.A - S t - P.β₀ * I t) (Icc ((n : ℝ) * T) ((n + 1) * T)) :=
      (continuousOn_const.sub hScn).sub (continuousOn_const.mul hIcn)
    have hd : ∀ u ∈ Ioo ((n : ℝ) * T) ((n + 1) * T),
        HasDerivAt S ((P.A - S u - P.β₀ * I u) * S u) u := by
      intro u hu
      have hSu := h.hasDerivAt_S n u hu
      convert hSu using 1
      ring
    have hform := linear_eq hnl ha hScn hd hu
    rw [hform]
    exact mul_pos hn (exp_pos _)
  have hnall : ∀ n : ℕ, 0 < S (n * T) := by
    intro n
    induction n with
    | zero => simpa using hS0
    | succ k ih =>
      have hmem : ((k + 1 : ℕ) : ℝ) * T ∈ Icc ((k : ℝ) * T) (((k : ℝ) + 1) * T) := by
        push_cast
        refine ⟨?_, le_rfl⟩
        nlinarith [hT]
      exact hstep k ih _ hmem
  have hmem := mem_Ico_floor T hT ht
  exact hstep ⌊t / T⌋₊ (hnall ⌊t / T⌋₊) t (Ico_subset_Icc_self hmem)

/-- Volterra Lyapunov function for the endemic equilibrium. -/
private noncomputable def lyap (P : Params) (S I : ℝ → ℝ) : ℝ → ℝ :=
  fun t => (S t - P.criticalLevel * log (S t)) +
    (I t - (P.A - P.criticalLevel) / P.β₀ * log (I t))

/-- The endemic equilibrium identities. -/
private theorem endemic_eq (P : Params) (hβ : 0 < P.β₀) :
    P.β₀ * P.criticalLevel = P.σ + P.g ∧
      P.A - P.β₀ * ((P.A - P.criticalLevel) / P.β₀) = P.criticalLevel := by
  refine ⟨?_, ?_⟩
  · rw [mul_comm]
    exact div_mul_cancel₀ _ hβ.ne'
  · have h2 : P.β₀ * ((P.A - P.criticalLevel) / P.β₀) = P.A - P.criticalLevel := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ hβ.ne'
    rw [h2]
    ring

/-- The infected stay positive. -/
private theorem pos_I (P : Params) {T : ℝ} (hT : 0 < T) {S I : ℝ → ℝ}
    (h : P.IsSolution T 0 S I) (hI0 : 0 < I 0) {t : ℝ} (ht : 0 ≤ t) : 0 < I t := by
  have hSc := contOn_S P hT h
  have hIc := contOn_I P hT h
  have hstep : ∀ n : ℕ, 0 < I (n * T) →
      ∀ u ∈ Icc ((n : ℝ) * T) ((n + 1) * T), 0 < I u := by
    intro n hn u hu
    have hnl : (n : ℝ) * T < (n + 1) * T := by nlinarith
    have hsub : Icc ((n : ℝ) * T) ((n + 1) * T) ⊆ Ici 0 := by
      intro y hy
      simp only [mem_Ici]
      exact (by positivity : (0 : ℝ) ≤ (n : ℝ) * T).trans hy.1
    have hScn := hSc.mono hsub
    have hIcn := hIc.mono hsub
    have ha : ContinuousOn (fun t => P.β₀ * S t - (P.σ + P.g))
        (Icc ((n : ℝ) * T) ((n + 1) * T)) :=
      (continuousOn_const.mul hScn).sub continuousOn_const
    have hd : ∀ u ∈ Ioo ((n : ℝ) * T) ((n + 1) * T),
        HasDerivAt I ((P.β₀ * S u - (P.σ + P.g)) * I u) u := by
      intro u hu
      have hIu := h.hasDerivAt_I n u hu
      convert hIu using 1
      ring
    have hform := linear_eq hnl ha hIcn hd hu
    rw [hform]
    exact mul_pos hn (exp_pos _)
  have hnall : ∀ n : ℕ, 0 < I (n * T) := by
    intro n
    induction n with
    | zero => simpa using hI0
    | succ k ih =>
      have hmem : ((k + 1 : ℕ) : ℝ) * T ∈ Icc ((k : ℝ) * T) (((k : ℝ) + 1) * T) := by
        push_cast
        refine ⟨?_, le_rfl⟩
        nlinarith [hT]
      exact hstep k ih _ hmem
  have hmem := mem_Ico_floor T hT ht
  exact hstep ⌊t / T⌋₊ (hnall ⌊t / T⌋₊) t (Ico_subset_Icc_self hmem)

/-- Derivative of the Lyapunov function off the pulse set. -/
private theorem hasDerivAt_lyap (P : Params) {T : ℝ} (hT : 0 < T) (hβ : 0 < P.β₀)
    {S I : ℝ → ℝ} (h : P.IsSolution T 0 S I) (hS0 : 0 < S 0) (hI0 : 0 < I 0)
    {t : ℝ} (ht : 0 < t) (hp : t ∉ range (fun n : ℕ => (n : ℝ) * T)) :
    HasDerivAt (lyap P S I) (-(S t - P.criticalLevel) ^ 2) t := by
  obtain ⟨n, hn⟩ := exists_mem_Ioo_of_not_pulse T hT ht hp
  have hSpos : 0 < S t := pos_S P hT h hS0 ht.le
  have hIpos : 0 < I t := pos_I P hT h hI0 ht.le
  have hS := h.hasDerivAt_S n t hn
  have hI := h.hasDerivAt_I n t hn
  have hlogS := hS.log hSpos.ne'
  have hlogI := hI.log hIpos.ne'
  have hVS : HasDerivAt (fun t => S t - P.criticalLevel * log (S t))
      ((S t * (P.A - S t) - P.β₀ * I t * S t) -
        P.criticalLevel * ((S t * (P.A - S t) - P.β₀ * I t * S t) / S t)) t :=
    hS.sub (hlogS.const_mul P.criticalLevel)
  have hVI : HasDerivAt (fun t => I t - (P.A - P.criticalLevel) / P.β₀ * log (I t))
      ((P.β₀ * I t * S t - (P.σ + P.g) * I t) -
        (P.A - P.criticalLevel) / P.β₀ *
          ((P.β₀ * I t * S t - (P.σ + P.g) * I t) / I t)) t :=
    hI.sub (hlogI.const_mul _)
  have hV := hVS.add hVI
  have hV' : HasDerivAt (lyap P S I)
      (((S t * (P.A - S t) - P.β₀ * I t * S t) -
        P.criticalLevel * ((S t * (P.A - S t) - P.β₀ * I t * S t) / S t)) +
        ((P.β₀ * I t * S t - (P.σ + P.g) * I t) -
          (P.A - P.criticalLevel) / P.β₀ *
            ((P.β₀ * I t * S t - (P.σ + P.g) * I t) / I t))) t := hV
  have hder : ((S t * (P.A - S t) - P.β₀ * I t * S t) -
      P.criticalLevel * ((S t * (P.A - S t) - P.β₀ * I t * S t) / S t)) +
      ((P.β₀ * I t * S t - (P.σ + P.g) * I t) -
        (P.A - P.criticalLevel) / P.β₀ *
          ((P.β₀ * I t * S t - (P.σ + P.g) * I t) / I t)) =
      -(S t - P.criticalLevel) ^ 2 := by
    obtain ⟨hId1, hId2⟩ := endemic_eq P hβ
    set s : ℝ := S t with hs
    set i : ℝ := I t with hi
    set c : ℝ := P.criticalLevel with hc
    set d : ℝ := (P.A - c) / P.β₀ with hd
    set l : ℝ := P.σ + P.g with hl
    set Sv : ℝ := s * (P.A - s) - P.β₀ * i * s with hSv
    set Iv : ℝ := P.β₀ * i * s - l * i with hIv
    have hSne : s ≠ 0 := hSpos.ne'
    have hIne : i ≠ 0 := hIpos.ne'
    have hbd : P.β₀ * d = P.A - c := by linarith [hId2]
    have e1 : P.A - P.β₀ * d - c = 0 := by linarith [hbd]
    have e2 : l - P.β₀ * c = 0 := by linarith [hId1]
    have h1 : s * (Sv - c * (Sv / s)) = (s - c) * Sv := by
      field_simp
    have h2 : i * (Iv - d * (Iv / i)) = (i - d) * Iv := by
      field_simp
    have hmul : s * i * ((Sv - c * (Sv / s)) + (Iv - d * (Iv / i))) =
        i * (s - c) * Sv + s * (i - d) * Iv := by
      calc s * i * ((Sv - c * (Sv / s)) + (Iv - d * (Iv / i)))
          = i * (s * (Sv - c * (Sv / s))) + s * (i * (Iv - d * (Iv / i))) := by ring
        _ = i * ((s - c) * Sv) + s * ((i - d) * Iv) := by rw [h1, h2]
        _ = i * (s - c) * Sv + s * (i - d) * Iv := by ring
    have hpoly : i * (s - c) * Sv + s * (i - d) * Iv = -(s * i * (s - c) ^ 2) := by
      rw [hSv, hIv]
      linear_combination (s * i * (s - c)) * e1 - (s * i * (i - d)) * e2
    have hder0 : s * i * ((Sv - c * (Sv / s)) + (Iv - d * (Iv / i))) =
        s * i * (-(s - c) ^ 2) := by
      rw [hmul, hpoly]
      ring
    have hsi : s * i ≠ 0 := mul_ne_zero hSne hIne
    exact mul_left_cancel₀ hsi hder0
  rw [hder] at hV'
  exact hV'

/-- The Lyapunov function is continuous on `[0, ∞)`. -/
private theorem contOn_lyap (P : Params) {T : ℝ} (hT : 0 < T)
    {S I : ℝ → ℝ} (h : P.IsSolution T 0 S I) (hS0 : 0 < S 0) (hI0 : 0 < I 0) :
    ContinuousOn (lyap P S I) (Ici 0) := by
  have hSc := contOn_S P hT h
  have hIc := contOn_I P hT h
  have hlogS : ContinuousOn (fun t => log (S t)) (Ici 0) :=
    continuousOn_log.comp' hSc (fun t ht => (pos_S P hT h hS0 ht).ne')
  have hlogI : ContinuousOn (fun t => log (I t)) (Ici 0) :=
    continuousOn_log.comp' hIc (fun t ht => (pos_I P hT h hI0 ht).ne')
  have h1 : ContinuousOn (fun t => S t - P.criticalLevel * log (S t)) (Ici 0) :=
    hSc.sub (continuousOn_const.mul hlogS)
  have h2 : ContinuousOn (fun t => I t - (P.A - P.criticalLevel) / P.β₀ * log (I t)) (Ici 0) :=
    hIc.sub (continuousOn_const.mul hlogI)
  exact h1.add h2

/-- Each Volterra term is minimized at its center. -/
private theorem volterra_ge (x k : ℝ) (hx : 0 < x) (hk : 0 < k) :
    k - k * log k ≤ x - k * log x := by
  have hln := log_le_sub_one_of_pos (div_pos hx hk)
  rw [log_div hx.ne' hk.ne'] at hln
  have hkx : k * (x / k) = x := by
    have hkne : k ≠ 0 := hk.ne'
    field_simp
  have h3 := mul_le_mul_of_nonneg_left hln hk.le
  have h4 : k * (x / k - 1) = x - k := by
    rw [mul_sub, hkx, mul_one]
  rw [mul_sub] at h3
  rw [h4] at h3
  linarith

/-- The Lyapunov function is bounded below. -/
private theorem lyap_lower (P : Params) (hc : 0 < P.criticalLevel)
    (hd : 0 < (P.A - P.criticalLevel) / P.β₀) {S I : ℝ → ℝ}
    (hS : ∀ t, 0 ≤ t → 0 < S t) (hI : ∀ t, 0 ≤ t → 0 < I t) {t : ℝ} (ht : 0 ≤ t) :
    (P.criticalLevel - P.criticalLevel * log P.criticalLevel) +
        ((P.A - P.criticalLevel) / P.β₀ -
          (P.A - P.criticalLevel) / P.β₀ * log ((P.A - P.criticalLevel) / P.β₀)) ≤
      lyap P S I t := by
  have h1 := volterra_ge (S t) P.criticalLevel (hS t ht) hc
  have h2 := volterra_ge (I t) ((P.A - P.criticalLevel) / P.β₀) (hI t ht) hd
  change _ ≤ (S t - P.criticalLevel * log (S t)) +
    (I t - (P.A - P.criticalLevel) / P.β₀ * log (I t))
  exact add_le_add h1 h2

/-- The Lyapunov function is nonincreasing on `[0, ∞)`. -/
private theorem lyap_anti (P : Params) {T : ℝ} (hT : 0 < T) (hβ : 0 < P.β₀)
    {S I : ℝ → ℝ} (h : P.IsSolution T 0 S I) (hS0 : 0 < S 0) (hI0 : 0 < I 0) :
    AntitoneOn (lyap P S I) (Ici 0) := by
  intro s hs t ht hst
  simp only [mem_Ici] at hs ht
  have hcont : ContinuousOn (lyap P S I) (Icc s t) :=
    (contOn_lyap P hT h hS0 hI0).mono (fun u hu => hs.trans hu.1)
  have hderiv : ∀ u ∈ Ioo s t \ range (fun n : ℕ => (n : ℝ) * T),
      HasDerivAt (lyap P S I) (-(S u - P.criticalLevel) ^ 2) u := by
    intro u hu
    have hu0 : 0 < u := lt_of_le_of_lt hs hu.1.1
    exact hasDerivAt_lyap P hT hβ h hS0 hI0 hu0 hu.2
  have hSct : ContinuousOn S (Icc s t) :=
    (contOn_S P hT h).mono (fun u hu => hs.trans hu.1)
  have hV' : ContinuousOn (fun u => -(S u - P.criticalLevel) ^ 2) (Icc s t) :=
    ((hSct.sub continuousOn_const).pow 2).neg
  have hint : IntervalIntegrable (fun u => -(S u - P.criticalLevel) ^ 2) volume s t :=
    hV'.intervalIntegrable_of_Icc hst
  have hcount : (range (fun n : ℕ => (n : ℝ) * T)).Countable := countable_range _
  have hFTC := integral_eq_of_hasDerivAt_off_countable_of_le (lyap P S I)
    (fun u => -(S u - P.criticalLevel) ^ 2) hst hcount hcont hderiv hint
  have hle : (∫ u in s..t, -(S u - P.criticalLevel) ^ 2) ≤ 0 := by
    have hmono := intervalIntegral.integral_mono_on hst hint intervalIntegrable_const
      (fun u hu => neg_nonpos.mpr (sq_nonneg (S u - P.criticalLevel)))
    simpa using hmono
  linarith [hFTC, hle]

/-- The susceptibles are bounded. -/
private theorem bound_S (P : Params) {T : ℝ} (hT : 0 < T) (hβ : 0 < P.β₀)
    (hc : 0 < P.criticalLevel) (hd : 0 < (P.A - P.criticalLevel) / P.β₀)
    {S I : ℝ → ℝ} (h : P.IsSolution T 0 S I) (hS0 : 0 < S 0) (hI0 : 0 < I 0) :
    ∃ M, ∀ t, 0 ≤ t → S t ≤ M := by
  have hSpos : ∀ t, 0 ≤ t → 0 < S t := fun t ht => pos_S P hT h hS0 ht
  have hIpos : ∀ t, 0 ≤ t → 0 < I t := fun t ht => pos_I P hT h hI0 ht
  have hanti := lyap_anti P hT hβ h hS0 hI0
  refine ⟨2 * (lyap P S I 0 - ((P.A - P.criticalLevel) / P.β₀ -
    (P.A - P.criticalLevel) / P.β₀ * log ((P.A - P.criticalLevel) / P.β₀))) +
    2 * (P.criticalLevel * log (2 * P.criticalLevel)) - 2 * P.criticalLevel, ?_⟩
  intro t ht
  have hV0 : (S t - P.criticalLevel * log (S t)) +
      (I t - (P.A - P.criticalLevel) / P.β₀ * log (I t)) ≤ lyap P S I 0 :=
    hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have hg := volterra_ge (I t) ((P.A - P.criticalLevel) / P.β₀) (hIpos t ht) hd
  have h2c : (0 : ℝ) < 2 * P.criticalLevel := by positivity
  have hlog : log (S t / (2 * P.criticalLevel)) ≤ S t / (2 * P.criticalLevel) - 1 :=
    log_le_sub_one_of_pos (div_pos (hSpos t ht) h2c)
  rw [log_div (hSpos t ht).ne' (ne_of_gt h2c)] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hc.le
  have hclear : P.criticalLevel * (S t / (2 * P.criticalLevel) - 1) =
      S t / 2 - P.criticalLevel := by
    have hcne : P.criticalLevel ≠ 0 := hc.ne'
    field_simp
  rw [mul_sub] at hmul
  rw [hclear] at hmul
  linarith [hV0, hg, hmul]

/-- The infected are bounded. -/
private theorem bound_I (P : Params) {T : ℝ} (hT : 0 < T) (hβ : 0 < P.β₀)
    (hc : 0 < P.criticalLevel) (hd : 0 < (P.A - P.criticalLevel) / P.β₀)
    {S I : ℝ → ℝ} (h : P.IsSolution T 0 S I) (hS0 : 0 < S 0) (hI0 : 0 < I 0) :
    ∃ M, ∀ t, 0 ≤ t → I t ≤ M := by
  have hSpos : ∀ t, 0 ≤ t → 0 < S t := fun t ht => pos_S P hT h hS0 ht
  have hIpos : ∀ t, 0 ≤ t → 0 < I t := fun t ht => pos_I P hT h hI0 ht
  have hanti := lyap_anti P hT hβ h hS0 hI0
  refine ⟨2 * (lyap P S I 0 - (P.criticalLevel -
    P.criticalLevel * log P.criticalLevel)) +
    2 * ((P.A - P.criticalLevel) / P.β₀ *
      log (2 * ((P.A - P.criticalLevel) / P.β₀))) -
    2 * ((P.A - P.criticalLevel) / P.β₀), ?_⟩
  intro t ht
  have hV0 : (S t - P.criticalLevel * log (S t)) +
      (I t - (P.A - P.criticalLevel) / P.β₀ * log (I t)) ≤ lyap P S I 0 :=
    hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have hf := volterra_ge (S t) P.criticalLevel (hSpos t ht) hc
  have h2d : (0 : ℝ) < 2 * ((P.A - P.criticalLevel) / P.β₀) := by positivity
  have hlog : log (I t / (2 * ((P.A - P.criticalLevel) / P.β₀))) ≤
      I t / (2 * ((P.A - P.criticalLevel) / P.β₀)) - 1 :=
    log_le_sub_one_of_pos (div_pos (hIpos t ht) h2d)
  rw [log_div (hIpos t ht).ne' (ne_of_gt h2d)] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hd.le
  have hclear : (P.A - P.criticalLevel) / P.β₀ *
      (I t / (2 * ((P.A - P.criticalLevel) / P.β₀)) - 1) =
      I t / 2 - (P.A - P.criticalLevel) / P.β₀ := by
    have hdne : (P.A - P.criticalLevel) / P.β₀ ≠ 0 := hd.ne'
    set d : ℝ := (P.A - P.criticalLevel) / P.β₀ with hddef
    field_simp
  rw [mul_sub] at hmul
  rw [hclear] at hmul
  linarith [hV0, hf, hmul]

/-- The susceptibles are Lipschitz on `[0, ∞)`. -/
private theorem lipschitz_S (P : Params) {T : ℝ} (hT : 0 < T)
    {S I : ℝ → ℝ} (h : P.IsSolution T 0 S I) {MS MI : ℝ}
    (hMS : ∀ t, 0 ≤ t → S t ≤ MS) (hMI : ∀ t, 0 ≤ t → I t ≤ MI)
    (hSnn : ∀ t, 0 ≤ t → 0 ≤ S t) (hInn : ∀ t, 0 ≤ t → 0 ≤ I t) :
    ∃ K, ∀ s t, 0 ≤ s → 0 ≤ t → |S s - S t| ≤ K * |s - t| := by
  refine ⟨|MS| * (|P.A| + |MS| + |P.β₀| * |MI|), ?_⟩
  have hcount : (range (fun n : ℕ => (n : ℝ) * T)).Countable := countable_range _
  have step : ∀ s t, 0 ≤ s → s ≤ t →
      |S s - S t| ≤ |MS| * (|P.A| + |MS| + |P.β₀| * |MI|) * |s - t| := by
    intro s t hs hst
    have hSct : ContinuousOn S (Icc s t) :=
      (contOn_S P hT h).mono (fun u hu => hs.trans hu.1)
    have hIct : ContinuousOn I (Icc s t) :=
      (contOn_I P hT h).mono (fun u hu => hs.trans hu.1)
    have hS'c : ContinuousOn (fun u => S u * (P.A - S u) - P.β₀ * I u * S u) (Icc s t) :=
      (hSct.mul (continuousOn_const.sub hSct)).sub
        ((continuousOn_const.mul hIct).mul hSct)
    have hint : IntervalIntegrable (fun u => S u * (P.A - S u) - P.β₀ * I u * S u) volume s t :=
      hS'c.intervalIntegrable_of_Icc hst
    have hderiv : ∀ u ∈ Ioo s t \ range (fun n : ℕ => (n : ℝ) * T),
        HasDerivAt S (S u * (P.A - S u) - P.β₀ * I u * S u) u := by
      intro u hu
      have hu0 : 0 < u := lt_of_le_of_lt hs hu.1.1
      obtain ⟨n, hn⟩ := exists_mem_Ioo_of_not_pulse T hT hu0 hu.2
      exact h.hasDerivAt_S n u hn
    have hFTC := integral_eq_of_hasDerivAt_off_countable_of_le S
      (fun u => S u * (P.A - S u) - P.β₀ * I u * S u) hst hcount hSct hderiv hint
    have hbound : ∀ x ∈ Set.uIoc s t, ‖S x * (P.A - S x) - P.β₀ * I x * S x‖ ≤
        |MS| * (|P.A| + |MS| + |P.β₀| * |MI|) := by
      intro x hx
      rw [uIoc_of_le hst] at hx
      have hx0 : 0 ≤ x := hs.trans_lt hx.1 |>.le
      have hSx : |S x| ≤ |MS| := by
        rw [abs_of_nonneg (hSnn x hx0)]
        exact (hMS x hx0).trans (le_abs_self MS)
      have hIx : |I x| ≤ |MI| := by
        rw [abs_of_nonneg (hInn x hx0)]
        exact (hMI x hx0).trans (le_abs_self MI)
      have e1 : |S x * (P.A - S x)| = |S x| * |P.A - S x| := abs_mul _ _
      have e2 : |P.β₀ * I x * S x| = |P.β₀| * |I x| * |S x| := by
        rw [abs_mul, abs_mul]
      have e3 : |P.A - S x| ≤ |P.A| + |S x| := abs_sub _ _
      have e4 : (0 : ℝ) ≤ |S x| := abs_nonneg _
      have hle : |S x * (P.A - S x) - P.β₀ * I x * S x| ≤
          |S x| * (|P.A| + |S x| + |P.β₀| * |I x|) := by
        calc |S x * (P.A - S x) - P.β₀ * I x * S x|
            ≤ |S x * (P.A - S x)| + |P.β₀ * I x * S x| := abs_sub _ _
          _ = |S x| * |P.A - S x| + |P.β₀| * |I x| * |S x| := by rw [e1, e2]
          _ ≤ |S x| * (|P.A| + |S x|) + |P.β₀| * |I x| * |S x| := by
              have hmul := mul_le_mul_of_nonneg_left e3 e4
              linarith
          _ = |S x| * (|P.A| + |S x| + |P.β₀| * |I x|) := by ring
      rw [Real.norm_eq_abs]
      calc |S x * (P.A - S x) - P.β₀ * I x * S x|
          ≤ |S x| * (|P.A| + |S x| + |P.β₀| * |I x|) := hle
        _ ≤ |MS| * (|P.A| + |MS| + |P.β₀| * |MI|) := by gcongr
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [hFTC, Real.norm_eq_abs, abs_sub_comm (S t) (S s), abs_sub_comm t s] at hnorm
    exact hnorm
  intro s t hs ht
  rcases le_total s t with hst | hst
  · exact step s t hs hst
  · have h2 := step t s ht hst
    rw [abs_sub_comm (S s) (S t), abs_sub_comm s t]
    exact h2

/-- The susceptibles tend to the critical level. -/
private theorem tendsto_S (P : Params) {T : ℝ} (hT : 0 < T) (hβ : 0 < P.β₀)
    (hc : 0 < P.criticalLevel) (hd : 0 < (P.A - P.criticalLevel) / P.β₀)
    {S I : ℝ → ℝ} (h : P.IsSolution T 0 S I)
    (hSnn : ∀ t, 0 ≤ t → 0 ≤ S t) (hInn : ∀ t, 0 ≤ t → 0 ≤ I t)
    (hS0 : 0 < S 0) (hI0 : 0 < I 0) :
    Tendsto S atTop (𝓝 P.criticalLevel) := by
  obtain ⟨MS, hMS⟩ := bound_S P hT hβ hc hd h hS0 hI0
  obtain ⟨MI, hMI⟩ := bound_I P hT hβ hc hd h hS0 hI0
  obtain ⟨K, hK⟩ := lipschitz_S P hT h hMS hMI hSnn hInn
  have hK' : ∀ s t, 0 ≤ s → 0 ≤ t → |S s - S t| ≤ (|K| + 1) * |s - t| := by
    intro s t hs ht
    have h1 := hK s t hs ht
    have h2 : K * |s - t| ≤ (|K| + 1) * |s - t| :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (abs_nonneg _)
    linarith [h1, h2]
  have hK1 : (0 : ℝ) < |K| + 1 := by positivity
  by_contra hcon
  rw [Metric.tendsto_nhds] at hcon
  push Not at hcon
  obtain ⟨ε, hε, hfreq⟩ := hcon
  rw [Filter.frequently_atTop] at hfreq
  set δ : ℝ := min (ε / (2 * (|K| + 1))) (1 / 2) with hδdef
  have hδ : 0 < δ := by
    rw [hδdef]
    exact lt_min (div_pos hε (by positivity)) (by norm_num)
  have hδ2 : δ ≤ 1 / 2 := by
    rw [hδdef]
    exact min_le_right _ _
  have hδε : (|K| + 1) * δ ≤ ε / 2 := by
    rw [hδdef]
    have h1 : min (ε / (2 * (|K| + 1))) (1 / 2) ≤ ε / (2 * (|K| + 1)) :=
      min_le_left _ _
    have h2 : (|K| + 1) * (ε / (2 * (|K| + 1))) = ε / 2 := by
      have hK1ne : |K| + 1 ≠ 0 := ne_of_gt hK1
      have h2ne : 2 * (|K| + 1) ≠ 0 := by positivity
      field_simp
    calc (|K| + 1) * min (ε / (2 * (|K| + 1))) (1 / 2)
        ≤ (|K| + 1) * (ε / (2 * (|K| + 1))) :=
          mul_le_mul_of_nonneg_left h1 hK1.le
      _ = ε / 2 := h2
  have hex : ∀ B : ℝ, ∃ u, B ≤ u ∧ 1 ≤ u ∧ ε ≤ |S u - P.criticalLevel| := by
    intro B
    obtain ⟨u, hu1, hu2⟩ := hfreq (max B 1)
    refine ⟨u, (le_max_left B 1).trans hu1, (le_max_right B 1).trans hu1, ?_⟩
    rwa [Real.dist_eq] at hu2
  choose g hgB hg1 hgε using hex
  have hrec : ∃ u : ℕ → ℝ, u 0 = g 1 ∧ ∀ n, u (n + 1) = g (u n + 3 * δ) := by
    refine ⟨fun n => Nat.iterate (fun prev => g (prev + 3 * δ)) n (g 1), ?_, ?_⟩
    · change Nat.iterate (fun prev => g (prev + 3 * δ)) 0 (g 1) = g 1
      simp [Function.iterate_zero]
    · intro n
      rw [← Nat.succ_eq_add_one]
      change Nat.iterate (fun prev => g (prev + 3 * δ)) (Nat.succ n) (g 1) =
        g (Nat.iterate (fun prev => g (prev + 3 * δ)) n (g 1) + 3 * δ)
      rw [Function.iterate_succ_apply']
  obtain ⟨u, hu0, hus⟩ := hrec
  have hu1 : ∀ n, 1 ≤ u n := by
    intro n
    induction n with
    | zero => rw [hu0]; exact hg1 1
    | succ k ih => rw [hus]; exact hg1 _
  have h3δ : ∀ n, u n + 3 * δ ≤ u (n + 1) := by
    intro n
    rw [hus]
    exact hgB _
  have hεn : ∀ n, ε ≤ |S (u n) - P.criticalLevel| := by
    intro n
    induction n with
    | zero => rw [hu0]; exact hgε 1
    | succ k ih => rw [hus]; exact hgε _
  have hpersist : ∀ n, ∀ v ∈ Icc (u n - δ) (u n + δ), ε / 2 ≤ |S v - P.criticalLevel| := by
    intro n v hv
    have hun0 : 0 ≤ u n := zero_le_one.trans (hu1 n)
    have hv0 : 0 ≤ v := by linarith [hv.1, hu1 n, hδ2]
    have hLip := hK' v (u n) hv0 hun0
    have hclose : |v - u n| ≤ δ := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hsmall : |S v - S (u n)| ≤ ε / 2 := by
      have h3 : (|K| + 1) * |v - u n| ≤ (|K| + 1) * δ :=
        mul_le_mul_of_nonneg_left hclose hK1.le
      have h4 : |S v - S (u n)| ≤ (|K| + 1) * δ := hLip.trans h3
      linarith [h4, hδε]
    have htri : |S (u n) - P.criticalLevel| ≤ |S (u n) - S v| + |S v - P.criticalLevel| := by
      have heq : S (u n) - P.criticalLevel =
          (S (u n) - S v) + (S v - P.criticalLevel) := by ring
      rw [heq]
      exact abs_add_le _ _
    rw [abs_sub_comm (S (u n)) (S v)] at htri
    linarith [hεn n, htri, hsmall]
  set c0 : ℝ := 2 * δ * (ε / 2) ^ 2 with hc0def
  have hc0 : 0 < c0 := by positivity
  have hdrop : ∀ n, lyap P S I (u n + δ) ≤ lyap P S I (u n - δ) - c0 := by
    intro n
    have hle' : u n - δ ≤ u n + δ := by linarith [le_of_lt hδ]
    have hnn : (0 : ℝ) ≤ u n - δ := by linarith [hu1 n, hδ2]
    have hcont : ContinuousOn (lyap P S I) (Icc (u n - δ) (u n + δ)) :=
      (contOn_lyap P hT h hS0 hI0).mono (fun w hw => hnn.trans hw.1)
    have hderiv : ∀ w ∈ Ioo (u n - δ) (u n + δ) \ range (fun m : ℕ => (m : ℝ) * T),
        HasDerivAt (lyap P S I) (-(S w - P.criticalLevel) ^ 2) w := by
      intro w hw
      have hw0 : 0 < w := lt_of_le_of_lt hnn hw.1.1
      exact hasDerivAt_lyap P hT hβ h hS0 hI0 hw0 hw.2
    have hSct : ContinuousOn S (Icc (u n - δ) (u n + δ)) :=
      (contOn_S P hT h).mono (fun w hw => hnn.trans hw.1)
    have hV' : ContinuousOn (fun w => -(S w - P.criticalLevel) ^ 2) (Icc (u n - δ) (u n + δ)) :=
      ((hSct.sub continuousOn_const).pow 2).neg
    have hint : IntervalIntegrable (fun w => -(S w - P.criticalLevel) ^ 2) volume (u n - δ)
        (u n + δ) :=
      hV'.intervalIntegrable_of_Icc hle'
    have hcount : (range (fun m : ℕ => (m : ℝ) * T)).Countable := countable_range _
    have hFTC := integral_eq_of_hasDerivAt_off_countable_of_le (lyap P S I)
      (fun w => -(S w - P.criticalLevel) ^ 2) hle' hcount hcont hderiv hint
    have hsq : ∀ v ∈ Icc (u n - δ) (u n + δ), (ε / 2) ^ 2 ≤ (S v - P.criticalLevel) ^ 2 := by
      intro v hv
      have h1 : (ε / 2) ^ 2 ≤ |S v - P.criticalLevel| ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hpersist n v hv) 2
      rwa [sq_abs] at h1
    have hintc : IntervalIntegrable (fun _ => -((ε / 2) ^ 2)) volume (u n - δ) (u n + δ) :=
      intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on hle' hint hintc
      (fun v hv => neg_le_neg (hsq v hv))
    have hlen : (u n + δ) - (u n - δ) = 2 * δ := by ring
    have hconst : (∫ _ in (u n - δ)..(u n + δ), -((ε / 2) ^ 2)) = -(2 * δ * (ε / 2) ^ 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
      ring
    rw [hc0def]
    linarith [hFTC, hmono, hconst]
  set Vmin : ℝ := (P.criticalLevel - P.criticalLevel * log P.criticalLevel) +
      ((P.A - P.criticalLevel) / P.β₀ -
        (P.A - P.criticalLevel) / P.β₀ * log ((P.A - P.criticalLevel) / P.β₀)) with hVmindef
  have hchain : ∀ n, lyap P S I (u n + δ) ≤ lyap P S I (u 0 + δ) - n * c0 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hanti := lyap_anti P hT hβ h hS0 hI0
      have hmem1 : u k + δ ∈ Ici (0 : ℝ) := mem_Ici.mpr (by linarith [hu1 k, le_of_lt hδ])
      have hmem2 : u (k + 1) - δ ∈ Ici (0 : ℝ) := mem_Ici.mpr (by linarith [hu1 (k + 1), hδ2])
      have hstep : u k + δ ≤ u (k + 1) - δ := by linarith [h3δ k]
      have hle1 := hanti hmem1 hmem2 hstep
      have hdropk := hdrop (k + 1)
      push_cast
      linarith [ih, hle1, hdropk]
  have hVmin : ∀ n, Vmin ≤ lyap P S I (u n + δ) := by
    intro n
    exact lyap_lower P hc hd (fun t ht => pos_S P hT h hS0 ht)
      (fun t ht => pos_I P hT h hI0 ht) (by linarith [hu1 n, hδ2, le_of_lt hδ])
  obtain ⟨n, hn⟩ := exists_nat_gt ((lyap P S I (u 0 + δ) - Vmin) / c0)
  have hnc0 : lyap P S I (u 0 + δ) - Vmin < n * c0 := by
    have hlt := mul_lt_mul_of_pos_right hn hc0
    rwa [div_mul_cancel₀ _ hc0.ne'] at hlt
  linarith [hchain n, hVmin n, hnc0]

/-- Forcing lemma: exponentially discounted forcing by a vanishing signal vanishes. -/
private theorem tendsto_forced (lam : ℝ) (hlam : 0 < lam) (R : ℝ → ℝ)
    (hRc : ContinuousOn R (Ici 1)) (hR0 : Tendsto R atTop (𝓝 0)) :
    Tendsto (fun t => exp (-(lam * t)) * ∫ s in (1 : ℝ)..t, exp (lam * s) * R s) atTop
      (𝓝 0) := by
  have hint : ∀ a b, 1 ≤ a → a ≤ b →
      IntervalIntegrable (fun s => exp (lam * s) * R s) volume a b := by
    intro a b ha hab
    have h1 : ContinuousOn (fun s => exp (lam * s)) (Icc a b) :=
      ((continuous_id.const_mul lam).rexp).continuousOn
    have h2 : ContinuousOn R (Icc a b) := hRc.mono (fun s hs => ha.trans hs.1)
    exact (h1.mul h2).intervalIntegrable_of_Icc hab
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpos : (0 : ℝ) < lam * ε / 2 := by positivity
  have hev : ∀ᶠ s in atTop, |R s| < lam * ε / 2 := by
    have h := (Metric.tendsto_nhds.1 hR0) (lam * ε / 2) hpos
    filter_upwards [h] with s hs
    rwa [Real.dist_eq, sub_zero] at hs
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 hev
  set T₀ : ℝ := max T₁ 1 with hT₀
  have hT₀1 : 1 ≤ T₀ := le_max_right _ _
  have hRb : ∀ s, T₀ ≤ s → |R s| ≤ lam * ε / 2 := fun s hs =>
    (hT₁ s ((le_max_left _ _).trans hs)).le
  have hG : ∀ s, HasDerivAt (fun s => exp (lam * s) * (ε / 2))
      (exp (lam * s) * (lam * ε / 2)) s := by
    intro s
    have h0 : HasDerivAt (fun s => lam * s) lam s := by
      simpa using ((hasDerivAt_id s).const_mul lam)
    have h1 : HasDerivAt (fun s => exp (lam * s)) (exp (lam * s) * lam) s := h0.exp
    have h2 := h1.mul_const (ε / 2)
    convert h2 using 1
    ring
  have hexpint : ∀ t, T₀ ≤ t →
      (∫ s in T₀..t, exp (lam * s) * (lam * ε / 2)) =
        exp (lam * t) * (ε / 2) - exp (lam * T₀) * (ε / 2) := by
    intro t ht
    have hcont : ContinuousOn (fun s => exp (lam * s) * (ε / 2)) (Icc T₀ t) :=
      (((continuous_id.const_mul lam).rexp).mul_const (ε / 2)).continuousOn
    have hint2 : IntervalIntegrable (fun s => exp (lam * s) * (lam * ε / 2)) volume T₀ t :=
      ((((continuous_id.const_mul lam).rexp).continuousOn.mul
        continuousOn_const)).intervalIntegrable_of_Icc ht
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont
      (fun s hs => hG s) hint2
  have hbound2 : ∀ t, T₀ ≤ t →
      ‖∫ s in T₀..t, exp (lam * s) * R s‖ ≤ ∫ s in T₀..t, exp (lam * s) * (lam * ε / 2) := by
    intro t ht
    refine intervalIntegral.norm_integral_le_of_norm_le ht ?_ ?_
    · filter_upwards with s hs
      have hs0 : T₀ ≤ s := hs.1.le
      have hRs := hRb s hs0
      rw [Real.norm_eq_abs, abs_mul]
      have he : (0 : ℝ) ≤ exp (lam * s) := (exp_pos _).le
      calc |exp (lam * s)| * |R s| ≤ |exp (lam * s)| * (lam * ε / 2) :=
            mul_le_mul_of_nonneg_left hRs (abs_nonneg _)
        _ = exp (lam * s) * (lam * ε / 2) := by rw [abs_of_nonneg he]
    · have h1 : ContinuousOn (fun s => exp (lam * s)) (Icc T₀ t) :=
        ((continuous_id.const_mul lam).rexp).continuousOn
      exact (h1.mul continuousOn_const).intervalIntegrable_of_Icc ht
  have hG1 : Tendsto (fun t => exp (-(lam * t)) *
      |∫ s in (1 : ℝ)..T₀, exp (lam * s) * R s|) atTop (𝓝 0) := by
    have h := (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hlam)).const_mul
      |∫ s in (1 : ℝ)..T₀, exp (lam * s) * R s|
    simpa [mul_comm] using h
  have hev1 : ∀ᶠ t in atTop, exp (-(lam * t)) *
      |∫ s in (1 : ℝ)..T₀, exp (lam * s) * R s| < ε / 2 :=
    hG1.eventually (eventually_of_mem (Iio_mem_nhds (by linarith [hε] : (0 : ℝ) < ε / 2))
      (fun y hy => hy))
  filter_upwards [hev1, eventually_ge_atTop T₀] with t ht1 ht2
  rw [Real.dist_eq, sub_zero]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint 1 T₀ le_rfl hT₀1)
    (hint T₀ t hT₀1 ht2)
  have he : (0 : ℝ) ≤ exp (-(lam * t)) := (exp_pos _).le
  have hdecomp : exp (-(lam * t)) * ∫ s in (1 : ℝ)..t, exp (lam * s) * R s =
      exp (-(lam * t)) * (∫ s in (1 : ℝ)..T₀, exp (lam * s) * R s) +
      exp (-(lam * t)) * (∫ s in T₀..t, exp (lam * s) * R s) := by
    rw [← hsplit]
    ring
  have hB : exp (-(lam * t)) * ‖∫ s in T₀..t, exp (lam * s) * R s‖ ≤ ε / 2 := by
    have h1 := hbound2 t ht2
    have h2 := hexpint t ht2
    have hle : exp (-(lam * t)) * ‖∫ s in T₀..t, exp (lam * s) * R s‖ ≤
        exp (-(lam * t)) * (exp (lam * t) * (ε / 2) - exp (lam * T₀) * (ε / 2)) :=
      mul_le_mul_of_nonneg_left (by linarith [h1, h2]) he
    have hid : exp (-(lam * t)) * (exp (lam * t) * (ε / 2) - exp (lam * T₀) * (ε / 2)) =
        (ε / 2) * (1 - exp (-(lam * t)) * exp (lam * T₀)) := by
      have he1 : exp (-(lam * t)) * exp (lam * t) = 1 := by
        rw [← exp_add, neg_add_cancel, exp_zero]
      linear_combination (ε / 2) * he1
    rw [hid] at hle
    have hnn : (0 : ℝ) ≤ exp (-(lam * t)) * exp (lam * T₀) := by positivity
    have hfin : (ε / 2) * (1 - exp (-(lam * t)) * exp (lam * T₀)) ≤ ε / 2 := by
      have h3 : (1 : ℝ) - exp (-(lam * t)) * exp (lam * T₀) ≤ 1 := by linarith [hnn]
      have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt (show (0 : ℝ) < ε / 2 by linarith [hε]))
      linarith [h4]
    linarith [hle, hfin]
  rw [hdecomp]
  have hfirst : |exp (-(lam * t)) * (∫ s in (1 : ℝ)..T₀, exp (lam * s) * R s)| < ε / 2 := by
    have heq : |exp (-(lam * t)) * (∫ s in (1 : ℝ)..T₀, exp (lam * s) * R s)| =
        exp (-(lam * t)) * |∫ s in (1 : ℝ)..T₀, exp (lam * s) * R s| := by
      rw [abs_mul, abs_of_nonneg he]
    rw [heq]
    exact ht1
  have hsecond : |exp (-(lam * t)) * (∫ s in T₀..t, exp (lam * s) * R s)| ≤ ε / 2 := by
    have heq : |exp (-(lam * t)) * (∫ s in T₀..t, exp (lam * s) * R s)| =
        exp (-(lam * t)) * ‖∫ s in T₀..t, exp (lam * s) * R s‖ := by
      rw [abs_mul, abs_of_nonneg he, Real.norm_eq_abs]
    rw [heq]
    exact hB
  calc |exp (-(lam * t)) * (∫ s in (1 : ℝ)..T₀, exp (lam * s) * R s) +
        exp (-(lam * t)) * (∫ s in T₀..t, exp (lam * s) * R s)|
        ≤ |exp (-(lam * t)) * (∫ s in (1 : ℝ)..T₀, exp (lam * s) * R s)| +
          |exp (-(lam * t)) * (∫ s in T₀..t, exp (lam * s) * R s)| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith [hfirst, hsecond]
    _ = ε := by ring

/-- Derivative of the integrating-factor product off the pulse set. -/
private theorem hasDerivAt_psi (P : Params) (hβ : 0 < P.β₀)
    {S I : ℝ → ℝ} {u : ℝ}
    (hS : HasDerivAt S (S u * (P.A - S u) - P.β₀ * I u * S u) u)
    (hI : HasDerivAt I (P.β₀ * I u * S u - (P.σ + P.g) * I u) u) :
    HasDerivAt (fun s => exp ((P.σ + P.g) * s) * ((S s + I s) -
      (P.criticalLevel + (P.A - P.criticalLevel) / P.β₀)))
      (exp ((P.σ + P.g) * u) *
        ((S u - P.criticalLevel) * (P.A + (P.σ + P.g) - S u - P.criticalLevel))) u := by
  have hE : HasDerivAt (fun s => exp ((P.σ + P.g) * s))
      (exp ((P.σ + P.g) * u) * (P.σ + P.g)) u := by
    have h0 : HasDerivAt (fun s => (P.σ + P.g) * s) (P.σ + P.g) u := by
      simpa using ((hasDerivAt_id u).const_mul (P.σ + P.g))
    exact h0.exp
  have hH : HasDerivAt (fun s => (S s + I s) -
      (P.criticalLevel + (P.A - P.criticalLevel) / P.β₀))
      ((S u * (P.A - S u) - P.β₀ * I u * S u) +
        (P.β₀ * I u * S u - (P.σ + P.g) * I u)) u :=
    (hS.add hI).sub_const _
  have hψu := hE.mul hH
  have hψu' : HasDerivAt (fun s => exp ((P.σ + P.g) * s) * ((S s + I s) -
      (P.criticalLevel + (P.A - P.criticalLevel) / P.β₀)))
      ((exp ((P.σ + P.g) * u) * (P.σ + P.g)) *
        (((S u + I u)) - (P.criticalLevel + (P.A - P.criticalLevel) / P.β₀)) +
        exp ((P.σ + P.g) * u) *
          (((S u * (P.A - S u) - P.β₀ * I u * S u)) +
            (P.β₀ * I u * S u - (P.σ + P.g) * I u))) u := hψu
  have hJ' : ((S u * (P.A - S u) - P.β₀ * I u * S u) +
      (P.β₀ * I u * S u - (P.σ + P.g) * I u)) =
      -((P.σ + P.g) * (((S u + I u)) -
        (P.criticalLevel + (P.A - P.criticalLevel) / P.β₀))) +
      (S u - P.criticalLevel) * (P.A + (P.σ + P.g) - S u - P.criticalLevel) := by
    obtain ⟨hId1, hId2⟩ := endemic_eq P hβ
    set d : ℝ := (P.A - P.criticalLevel) / P.β₀ with hddef
    have e1 : P.A - P.β₀ * d - P.criticalLevel = 0 := by linarith [hId2]
    have e2 : (P.σ + P.g) - P.β₀ * P.criticalLevel = 0 := by linarith [hId1]
    linear_combination P.criticalLevel * e1 - d * e2
  have hderψ : exp ((P.σ + P.g) * u) *
      ((S u - P.criticalLevel) * (P.A + (P.σ + P.g) - S u - P.criticalLevel)) =
      (exp ((P.σ + P.g) * u) * (P.σ + P.g)) *
        (((S u + I u)) - (P.criticalLevel + (P.A - P.criticalLevel) / P.β₀)) +
        exp ((P.σ + P.g) * u) *
          (((S u * (P.A - S u) - P.β₀ * I u * S u)) +
            (P.β₀ * I u * S u - (P.σ + P.g) * I u)) := by
    have hJ'' : (S u - P.criticalLevel) * (P.A + (P.σ + P.g) - S u - P.criticalLevel) =
        (P.σ + P.g) * (((S u + I u)) -
          (P.criticalLevel + (P.A - P.criticalLevel) / P.β₀)) +
        (((S u * (P.A - S u) - P.β₀ * I u * S u)) +
          (P.β₀ * I u * S u - (P.σ + P.g) * I u)) := by
      linarith [hJ']
    rw [hJ'']
    ring
  rw [← hderψ] at hψu'
  exact hψu'

/-- The infected tend to the endemic level. -/
private theorem tendsto_I (P : Params) {T : ℝ} (hT : 0 < T) (hβ : 0 < P.β₀)
    (hσg : 0 < P.σ + P.g) {S I : ℝ → ℝ} (h : P.IsSolution T 0 S I)
    (hSstar : Tendsto S atTop (𝓝 P.criticalLevel)) :
    Tendsto I atTop (𝓝 ((P.A - P.criticalLevel) / P.β₀)) := by
  have hR0 : Tendsto (fun t => (S t - P.criticalLevel) *
      (P.A + (P.σ + P.g) - S t - P.criticalLevel)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => S t - P.criticalLevel) atTop (𝓝 0) := by
      have hsub : Tendsto (fun t => S t - P.criticalLevel) atTop
          (𝓝 (P.criticalLevel - P.criticalLevel)) :=
        hSstar.sub tendsto_const_nhds
      simpa using hsub
    have h2 : Tendsto (fun t => P.A + (P.σ + P.g) - S t - P.criticalLevel) atTop
        (𝓝 (P.A + (P.σ + P.g) - P.criticalLevel - P.criticalLevel)) :=
      (tendsto_const_nhds.sub hSstar).sub tendsto_const_nhds
    have h3 := h1.mul h2
    simpa using h3
  have hRc : ContinuousOn (fun t => (S t - P.criticalLevel) *
      (P.A + (P.σ + P.g) - S t - P.criticalLevel)) (Ici 1) := by
    have hS1 : ContinuousOn S (Ici 1) :=
      (contOn_S P hT h).mono (Ici_subset_Ici.mpr zero_le_one)
    exact (hS1.sub continuousOn_const).mul
      ((continuousOn_const.sub hS1).sub continuousOn_const)
  have hforced := tendsto_forced (P.σ + P.g) hσg _ hRc hR0
  have hid : ∀ t, 1 ≤ t → (S t + I t) -
      (P.criticalLevel + (P.A - P.criticalLevel) / P.β₀) =
      exp (-((P.σ + P.g) * t)) *
        (exp ((P.σ + P.g) * 1) *
          (((S 1 + I 1)) - (P.criticalLevel + (P.A - P.criticalLevel) / P.β₀))) +
      exp (-((P.σ + P.g) * t)) * ∫ s in (1 : ℝ)..t, exp ((P.σ + P.g) * s) *
        ((S s - P.criticalLevel) * (P.A + (P.σ + P.g) - S s - P.criticalLevel)) := by
    intro t ht
    have hSct : ContinuousOn S (Icc 1 t) :=
      (contOn_S P hT h).mono (fun u hu => zero_le_one.trans hu.1)
    have hIct : ContinuousOn I (Icc 1 t) :=
      (contOn_I P hT h).mono (fun u hu => zero_le_one.trans hu.1)
    have hcont : ContinuousOn (fun s => exp ((P.σ + P.g) * s) * ((S s + I s) -
        (P.criticalLevel + (P.A - P.criticalLevel) / P.β₀))) (Icc 1 t) :=
      (((continuous_id.const_mul (P.σ + P.g)).rexp).continuousOn.mul
        ((hSct.add hIct).sub continuousOn_const))
    have hderiv : ∀ u ∈ Ioo 1 t \ range (fun n : ℕ => (n : ℝ) * T),
        HasDerivAt (fun s => exp ((P.σ + P.g) * s) * ((S s + I s) -
          (P.criticalLevel + (P.A - P.criticalLevel) / P.β₀)))
          (exp ((P.σ + P.g) * u) *
            ((S u - P.criticalLevel) * (P.A + (P.σ + P.g) - S u - P.criticalLevel))) u := by
      intro u hu
      have hu0 : 0 < u := lt_of_le_of_lt zero_le_one hu.1.1
      obtain ⟨n, hn⟩ := exists_mem_Ioo_of_not_pulse T hT hu0 hu.2
      exact hasDerivAt_psi P hβ (h.hasDerivAt_S n u hn) (h.hasDerivAt_I n u hn)
    have hintψ : IntervalIntegrable (fun s => exp ((P.σ + P.g) * s) *
        ((S s - P.criticalLevel) * (P.A + (P.σ + P.g) - S s - P.criticalLevel)))
        volume 1 t := by
      have hE : ContinuousOn (fun s => exp ((P.σ + P.g) * s)) (Icc 1 t) :=
        ((continuous_id.const_mul (P.σ + P.g)).rexp).continuousOn
      have hR : ContinuousOn (fun s => (S s - P.criticalLevel) *
          (P.A + (P.σ + P.g) - S s - P.criticalLevel)) (Icc 1 t) :=
        ((hSct.sub continuousOn_const).mul
          ((continuousOn_const.sub hSct).sub continuousOn_const))
      exact (hE.mul hR).intervalIntegrable_of_Icc ht
    have hcount : (range (fun n : ℕ => (n : ℝ) * T)).Countable := countable_range _
    have hFTC := integral_eq_of_hasDerivAt_off_countable_of_le
      (fun s => exp ((P.σ + P.g) * s) * ((S s + I s) -
        (P.criticalLevel + (P.A - P.criticalLevel) / P.β₀)))
      (fun s => exp ((P.σ + P.g) * s) *
        ((S s - P.criticalLevel) * (P.A + (P.σ + P.g) - S s - P.criticalLevel)))
      ht hcount hcont hderiv hintψ
    have hFTC' : (∫ s in (1 : ℝ)..t, exp ((P.σ + P.g) * s) *
        ((S s - P.criticalLevel) * (P.A + (P.σ + P.g) - S s - P.criticalLevel))) =
        exp ((P.σ + P.g) * t) * (((S t + I t)) -
          (P.criticalLevel + (P.A - P.criticalLevel) / P.β₀)) -
        exp ((P.σ + P.g) * 1) * (((S 1 + I 1)) -
          (P.criticalLevel + (P.A - P.criticalLevel) / P.β₀)) := hFTC
    have he : exp (-((P.σ + P.g) * t)) * exp ((P.σ + P.g) * t) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    have key : exp (-((P.σ + P.g) * t)) *
        (∫ s in (1 : ℝ)..t, exp ((P.σ + P.g) * s) *
          ((S s - P.criticalLevel) * (P.A + (P.σ + P.g) - S s - P.criticalLevel))) =
        ((S t + I t) - (P.criticalLevel + (P.A - P.criticalLevel) / P.β₀)) -
        exp (-((P.σ + P.g) * t)) * (exp ((P.σ + P.g) * 1) *
          (((S 1 + I 1)) - (P.criticalLevel + (P.A - P.criticalLevel) / P.β₀))) := by
      rw [hFTC']
      linear_combination (((S t + I t)) -
        (P.criticalLevel + (P.A - P.criticalLevel) / P.β₀)) * he
    linarith [key]
  have hF1 : Tendsto (fun t => exp (-((P.σ + P.g) * t)) *
      (exp ((P.σ + P.g) * 1) *
        (((S 1 + I 1)) - (P.criticalLevel + (P.A - P.criticalLevel) / P.β₀)))) atTop
      (𝓝 0) := by
    have h := (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hσg)).const_mul
      (exp ((P.σ + P.g) * 1) *
        (((S 1 + I 1)) - (P.criticalLevel + (P.A - P.criticalLevel) / P.β₀)))
    simpa [mul_comm] using h
  have hJ0 : Tendsto (fun t => (S t + I t) -
      (P.criticalLevel + (P.A - P.criticalLevel) / P.β₀)) atTop (𝓝 0) := by
    have hsum := hF1.add hforced
    have heq : (fun t => (S t + I t) -
        (P.criticalLevel + (P.A - P.criticalLevel) / P.β₀)) =ᶠ[atTop] (fun t =>
        exp (-((P.σ + P.g) * t)) *
          (exp ((P.σ + P.g) * 1) *
            (((S 1 + I 1)) - (P.criticalLevel + (P.A - P.criticalLevel) / P.β₀))) +
        exp (-((P.σ + P.g) * t)) * ∫ s in (1 : ℝ)..t, exp ((P.σ + P.g) * s) *
          ((S s - P.criticalLevel) * (P.A + (P.σ + P.g) - S s - P.criticalLevel))) := by
      filter_upwards [eventually_ge_atTop 1] with t ht
      exact hid t ht
    rw [tendsto_congr' heq]
    simpa using hsum
  have hJ : Tendsto (fun t => S t + I t) atTop
      (𝓝 (P.criticalLevel + (P.A - P.criticalLevel) / P.β₀)) := by
    have hsum : Tendsto (fun t => ((S t + I t) -
        (P.criticalLevel + (P.A - P.criticalLevel) / P.β₀)) +
        (P.criticalLevel + (P.A - P.criticalLevel) / P.β₀)) atTop
        (𝓝 (0 + (P.criticalLevel + (P.A - P.criticalLevel) / P.β₀))) :=
      hJ0.add tendsto_const_nhds
    simpa using hsum
  have hI : Tendsto (fun t => (S t + I t) - S t) atTop
      (𝓝 ((P.criticalLevel + (P.A - P.criticalLevel) / P.β₀) - P.criticalLevel)) :=
    hJ.sub hSstar
  have hIfin : Tendsto I atTop (𝓝 ((P.A - P.criticalLevel) / P.β₀)) := by
    have heq1 : (fun t => (S t + I t) - S t) = I := by
      funext t
      ring
    have heq2 : (P.criticalLevel + (P.A - P.criticalLevel) / P.β₀) - P.criticalLevel =
        (P.A - P.criticalLevel) / P.β₀ := by ring
    rw [heq1, heq2] at hI
    exact hI
  exact hIfin

/-- **Theorem A (5): convergence to the endemic equilibrium without vaccination.** For
`A, β₀, σ + g, T > 0`, `S_c < A` and `p = 0`, every solution `(S, I)` that is nonnegative on
`[0, ∞)` and has `S(0) > 0` and `I(0) > 0` tends to the endemic equilibrium `(S_c, (A - S_c) / β₀)`
of Eq. (7).

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.3, Eq. (7), and
Section 3.4, Theorem A (5). -/
public theorem tendsto_endemic_of_p_eq_zero (P : Params) {T : ℝ} (hA : 0 < P.A)
    (hβ : 0 < P.β₀) (hσg : 0 < P.σ + P.g) (hc : P.criticalLevel < P.A) (hT : 0 < T)
    {S I : ℝ → ℝ} (h : P.IsSolution T 0 S I) (hS : ∀ t, 0 ≤ t → 0 ≤ S t)
    (hI : ∀ t, 0 ≤ t → 0 ≤ I t) (hS0 : 0 < S 0) (hI0 : 0 < I 0) :
    Tendsto S atTop (𝓝 P.criticalLevel) ∧
      Tendsto I atTop (𝓝 ((P.A - P.criticalLevel) / P.β₀)) := by
  have _ : 0 < P.A := hA
  have hSc : 0 < P.criticalLevel := div_pos hσg hβ
  have hIstar : 0 < (P.A - P.criticalLevel) / P.β₀ := div_pos (sub_pos.2 hc) hβ
  have hSlim := tendsto_S P hT hβ hSc hIstar h hS hI hS0 hI0
  exact ⟨hSlim, tendsto_I P hT hβ hσg h hSlim⟩

end Domains.Biology.Epidemiology.PulseVaccinationLogisticSITendstoEndemicOfPEqZero
