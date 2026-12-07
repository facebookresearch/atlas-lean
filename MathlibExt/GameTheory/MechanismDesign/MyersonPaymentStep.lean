/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Mechanisms.MyersonPayment

/-!
# Myerson payments of step allocation curves

An own-bid allocation curve `Q` that agrees, almost everywhere on `(0, b]` and at `b` itself,
with a constant `c` plus jumps of size `h k` at the breakpoints `z k ≥ 0`, each jump counted
from its breakpoint on (`Q t = c + ∑ k, if z k ≤ t then h k else 0`), has Myerson payment
`myersonPayment Q b = b * Q b - ∫₀ᵇ Q` equal to the sum of breakpoint times jump over the
breakpoints `z k ≤ b`, at every bid `b ≥ 0` (Roughgarden 2013, Lecture 3, formula (6)). The
jumps may have either sign and the breakpoints need not be distinct or sorted, so no
monotonicity is assumed.

## Main result

* `myersonPayment_eq_sum_of_step`: `myersonPayment Q b = ∑ k, if z k ≤ b then z k * h k else 0`.
* `myersonPayment_eq_sum_of_step_of_forall`: the pointwise special case, assuming the step
  equality at every `t ≥ 0`.

## References

* T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford University, Fall 2013,
  Lecture 3 (Myerson's lemma), Section 5, formula (6), and Section 6 (the Vickrey auction as a
  one-breakpoint case).
-/

public section

namespace MathlibExt.GameTheory.MechanismDesign

private theorem step_indicator_Iio (z h : ℝ) :
    (fun t : ℝ => if t < z then h else 0)
      = Set.indicator (Set.Iio z) (fun _ : ℝ => h) := by
  funext t
  by_cases ht : t < z
  · rw [ite_eq_left ht, Set.indicator_of_mem (Set.mem_Iio.mpr ht) (fun _ : ℝ => h)]
  · rw [ite_eq_right ht,
      Set.indicator_of_notMem (fun hmem => ht (Set.mem_Iio.mp hmem)) (fun _ : ℝ => h)]

private theorem step_indicator_Ici (z h : ℝ) :
    (fun t : ℝ => if z ≤ t then h else 0)
      = Set.indicator (Set.Ici z) (fun _ : ℝ => h) := by
  funext t
  by_cases ht : z ≤ t
  · rw [ite_eq_left ht, Set.indicator_of_mem (Set.mem_Ici.mpr ht) (fun _ : ℝ => h)]
  · rw [ite_eq_right ht,
      Set.indicator_of_notMem (fun hmem => ht (Set.mem_Ici.mp hmem)) (fun _ : ℝ => h)]

private theorem step_integrable_Iio (z h b : ℝ) :
    MeasureTheory.Integrable (fun t : ℝ => if t < z then h else 0)
      (MeasureTheory.volume.restrict (Set.Ioc 0 b)) := by
  rw [step_indicator_Iio]
  exact MeasureTheory.Integrable.indicator (MeasureTheory.integrable_const h) measurableSet_Iio

private theorem step_integrable_Ici (z h b : ℝ) :
    MeasureTheory.Integrable (fun t : ℝ => if z ≤ t then h else 0)
      (MeasureTheory.volume.restrict (Set.Ioc 0 b)) := by
  rw [step_indicator_Ici]
  exact MeasureTheory.Integrable.indicator (MeasureTheory.integrable_const h) measurableSet_Ici

private theorem step_cap_eq (z b : ℝ) :
    Set.Iio z ∩ Set.Ioc 0 b = (if z ≤ b then Set.Ioo 0 z else Set.Ioc 0 b) := by
  by_cases hzb : z ≤ b
  · simp only [ite_eq_left hzb]
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro ⟨htz, h0, -⟩
      exact ⟨h0, htz⟩
    · rintro ⟨h0, htz⟩
      exact ⟨htz, h0, le_trans (le_of_lt htz) hzb⟩
  · simp only [ite_eq_right hzb]
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc]
    constructor
    · rintro ⟨-, h⟩
      exact h
    · intro h
      exact ⟨lt_of_le_of_lt h.2 (lt_of_not_ge hzb), h⟩

private theorem step_integral_Iio (z h b : ℝ) (hz : 0 ≤ z) (hb : 0 ≤ b) :
    MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioc 0 b))
        (fun t : ℝ => if t < z then h else 0)
      = (if z ≤ b then z else b) * h := by
  rw [step_indicator_Iio]
  have h1 : MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioc 0 b))
        (Set.indicator (Set.Iio z) (fun _ : ℝ => h))
      = MeasureTheory.integral
        ((MeasureTheory.volume.restrict (Set.Ioc 0 b)).restrict (Set.Iio z))
        (fun _ : ℝ => h) :=
    MeasureTheory.integral_indicator measurableSet_Iio
  rw [h1, MeasureTheory.Measure.restrict_restrict measurableSet_Iio, step_cap_eq z b]
  by_cases hzb : z ≤ b
  · simp only [ite_eq_left hzb]
    have h2 : MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioo 0 z))
        (fun _ : ℝ => h) = (MeasureTheory.volume.real (Set.Ioo 0 z)) • h :=
      MeasureTheory.setIntegral_const h
    rw [h2, Real.volume_real_Ioo_of_le hz, smul_eq_mul, sub_zero]
  · simp only [ite_eq_right hzb]
    have h2 : MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioc 0 b))
        (fun _ : ℝ => h) = (MeasureTheory.volume.real (Set.Ioc 0 b)) • h :=
      MeasureTheory.setIntegral_const h
    rw [h2, Real.volume_real_Ioc_of_le hb, smul_eq_mul, sub_zero]

private theorem step_integral_Ici (z h b : ℝ) (hz : 0 ≤ z) (hb : 0 ≤ b) :
    MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioc 0 b))
        (fun t : ℝ => if z ≤ t then h else 0)
      = b * h - (if z ≤ b then z else b) * h := by
  have hsub : (fun t : ℝ => if z ≤ t then h else 0)
      = fun t => (fun _ : ℝ => h) t - (fun a : ℝ => if a < z then h else 0) t := by
    funext t
    by_cases ht : z ≤ t
    · change (if z ≤ t then h else 0) = h - (if t < z then h else 0)
      rw [ite_eq_left ht, ite_eq_right (not_lt_of_ge ht), sub_zero]
    · change (if z ≤ t then h else 0) = h - (if t < z then h else 0)
      rw [ite_eq_right ht, ite_eq_left (lt_of_not_ge ht), sub_self]
  rw [hsub]
  have hsub_int := MeasureTheory.integral_sub (MeasureTheory.integrable_const h)
    (step_integrable_Iio z h b)
  rw [hsub_int]
  have hconst : MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioc 0 b))
      (fun _ : ℝ => h) = b * h := by
    have h2 : MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioc 0 b))
        (fun _ : ℝ => h) = (MeasureTheory.volume.real (Set.Ioc 0 b)) • h :=
      MeasureTheory.setIntegral_const h
    rw [h2, Real.volume_real_Ioc_of_le hb, smul_eq_mul, sub_zero]
  rw [hconst, step_integral_Iio z h b hz hb]

private theorem step_integral_Q {ι : Type*} [Fintype ι] (c : ℝ) (z h : ι → ℝ)
    (hz : ∀ k, 0 ≤ z k) {Q : ℝ → ℝ} {b : ℝ}
    (hQ : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc 0 b)),
      Q t = c + ∑ k, if z k ≤ t then h k else 0)
    (hb : 0 ≤ b) :
    intervalIntegral Q 0 b MeasureTheory.volume
      = b * c + ∑ k, (b * h k - (if z k ≤ b then z k else b) * h k) := by
  have hle : intervalIntegral Q 0 b MeasureTheory.volume
      = MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioc 0 b)) Q :=
    intervalIntegral.integral_of_le hb
  rw [hle]
  have hcongr : MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioc 0 b)) Q
      = MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioc 0 b))
        (fun t => c + ∑ k, if z k ≤ t then h k else 0) :=
    MeasureTheory.setIntegral_congr_ae measurableSet_Ioc
      (MeasureTheory.ae_imp_of_ae_restrict hQ)
  rw [hcongr]
  have hC : MeasureTheory.Integrable (fun _ : ℝ => c)
      (MeasureTheory.volume.restrict (Set.Ioc 0 b)) := MeasureTheory.integrable_const c
  have hS : ∀ k ∈ Finset.univ, MeasureTheory.Integrable
      (fun t : ℝ => if z k ≤ t then h k else 0)
      (MeasureTheory.volume.restrict (Set.Ioc 0 b)) :=
    fun k _ => step_integrable_Ici (z k) (h k) b
  have hSum := MeasureTheory.integrable_finsetSum Finset.univ hS
  have hEqSum : MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioc 0 b))
        (fun a => ∑ k, if z k ≤ a then h k else 0)
      = ∑ k, (b * h k - (if z k ≤ b then z k else b) * h k) := by
    have hfin' : MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioc 0 b))
          (fun a => ∑ k, if z k ≤ a then h k else 0)
        = ∑ k, MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioc 0 b))
          (fun t => if z k ≤ t then h k else 0) :=
      MeasureTheory.integral_finsetSum Finset.univ hS
    rw [hfin']
    apply Finset.sum_congr rfl
    intro k _
    exact step_integral_Ici (z k) (h k) b (hz k) hb
  have hconst : MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioc 0 b))
      (fun _ : ℝ => c) = b * c := by
    have h2 : MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioc 0 b))
        (fun _ : ℝ => c) = (MeasureTheory.volume.real (Set.Ioc 0 b)) • c :=
      MeasureTheory.setIntegral_const c
    rw [h2, Real.volume_real_Ioc_of_le hb, smul_eq_mul, sub_zero]
  have hmain : MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioc 0 b))
        (fun t => c + ∑ k, if z k ≤ t then h k else 0)
      = MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioc 0 b)) (fun _ : ℝ => c)
        + MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioc 0 b))
          (fun a => ∑ k, if z k ≤ a then h k else 0) :=
    MeasureTheory.integral_add hC hSum
  rw [hmain, hconst, hEqSum]

/-- **Myerson payment of a step allocation curve.** If the allocation curve `Q` agrees,
almost everywhere on `(0, b]` and at `b` itself, with the constant `c` plus a jump of size
`h k` at each breakpoint `z k ≥ 0`, counted from the breakpoint on, then at every bid `b ≥ 0`
the Myerson payment `myersonPayment Q b = b * Q b - ∫₀ᵇ Q` is the sum of `z k * h k` over the
breakpoints `z k ≤ b` (Roughgarden 2013, Lecture 3, formula (6)). The values of `Q` at
breakpoints below `b` are unconstrained, so a curve that loses ties, taking the lower value
at a breakpoint, is covered. -/
theorem myersonPayment_eq_sum_of_step {ι : Type*} [Fintype ι] (c : ℝ) (z h : ι → ℝ)
    (hz : ∀ k, 0 ≤ z k) {Q : ℝ → ℝ} {b : ℝ}
    (hQ : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc 0 b)),
      Q t = c + ∑ k, if z k ≤ t then h k else 0)
    (hQb : Q b = c + ∑ k, if z k ≤ b then h k else 0)
    (hb : 0 ≤ b) : myersonPayment Q b = ∑ k, if z k ≤ b then z k * h k else 0 := by
  have hpay : myersonPayment Q b
      = b * Q b - intervalIntegral Q 0 b MeasureTheory.volume := rfl
  rw [hpay, hQb, step_integral_Q c z h hz hQ hb]
  have e1 : b * (c + ∑ k, (if z k ≤ b then h k else 0))
        - (b * c + ∑ k, (b * h k - (if z k ≤ b then z k else b) * h k))
      = b * (∑ k, (if z k ≤ b then h k else 0))
        - ∑ k, (b * h k - (if z k ≤ b then z k else b) * h k) := by
    ring
  rw [e1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hzb : z k ≤ b
  · simp only [ite_eq_left hzb]
    ring
  · simp only [ite_eq_right hzb]
    ring

/-- Pointwise special case of `myersonPayment_eq_sum_of_step`. -/
theorem myersonPayment_eq_sum_of_step_of_forall {ι : Type*} [Fintype ι] (c : ℝ)
    (z h : ι → ℝ) (hz : ∀ k, 0 ≤ z k) {Q : ℝ → ℝ}
    (hQ : ∀ t, 0 ≤ t → Q t = c + ∑ k, if z k ≤ t then h k else 0) {b : ℝ}
    (hb : 0 ≤ b) : myersonPayment Q b = ∑ k, if z k ≤ b then z k * h k else 0 := by
  have hQae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc 0 b)),
      Q t = c + ∑ k, if z k ≤ t then h k else 0 := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun t ht =>
      hQ t (le_of_lt (Set.mem_Ioc.mp ht).1)
  exact myersonPayment_eq_sum_of_step c z h hz hQae (hQ b hb) hb

end MathlibExt.GameTheory.MechanismDesign
