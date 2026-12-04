/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.BulowKlempererIntegrable
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.BulowKlemperer
open MathlibExt.GameTheory.MechanismDesign.SingleParameter (virtualValue densityLaw)

namespace MathlibExtTest.GameTheory.MechanismDesign.BulowKlempererIntegrable

/-! ### A positive lower endpoint: uniform values on `[1, 2]`

The bounded-density theorem needs the support `[0, h]`; here the lowest value is `1`. -/

theorem shifted_integral_eq_one : ∫ t in (1 : ℝ)..2, (fun _ => (1 : ℝ)) t = 1 := by
  norm_num

theorem shifted_virtualValue (t : ℝ) :
    virtualValue (fun _ => (1 : ℝ)) 1 2 shifted_integral_eq_one t = 2 * t - 2 := by
  unfold virtualValue
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, div_one]
  ring

/-- Bulow–Klemperer for uniform values on `[1, 2]`. -/
example {n : ℕ} {p x : (Fin n → ℝ) → Fin n → ℝ}
    (hM : IsAdmissible (densityLaw (fun _ => (1 : ℝ)) 1 2) 1 2 n p x) :
    ∫ t, ∑ i, x t i ∂(Measure.pi fun _ : Fin n => densityLaw (fun _ => (1 : ℝ)) 1 2) ≤
      ∫ t, vickreyPrice t
        ∂(Measure.pi fun _ : Fin (n + 1) => densityLaw (fun _ => (1 : ℝ)) 1 2) := by
  refine integral_sum_pay_le_integral_vickreyPrice_of_integrable (by norm_num) (by norm_num)
    (continuousOn_const.integrableOn_Icc) (ae_of_all _ fun _ => one_pos) shifted_integral_eq_one
    (ψ := virtualValue (fun _ => (1 : ℝ)) 1 2 shifted_integral_eq_one) ?_
    (ae_of_all _ fun _ => rfl) hM
  intro s _ t _ hst
  rw [shifted_virtualValue, shifted_virtualValue]
  linarith

/-- A concrete instance: the two-bidder Vickrey auction on `[1, 2]` against the three-bidder
one. -/
example :
    ∫ t, ∑ i, (QuasilinearMechanism.vickrey 2).pay t i
        ∂(Measure.pi fun _ : Fin 2 => densityLaw (fun _ => (1 : ℝ)) 1 2) ≤
      ∫ t, vickreyPrice t ∂(Measure.pi fun _ : Fin 3 => densityLaw (fun _ => (1 : ℝ)) 1 2) := by
  have := SingleParameter.isProbabilityMeasure_densityLaw (by norm_num)
    (continuousOn_const.integrableOn_Icc) (ae_of_all _ fun _ => zero_le_one)
    shifted_integral_eq_one
  refine integral_sum_pay_le_integral_vickreyPrice_of_integrable (by norm_num) (by norm_num)
    (continuousOn_const.integrableOn_Icc) (ae_of_all _ fun _ => one_pos) shifted_integral_eq_one
    (ψ := virtualValue (fun _ => (1 : ℝ)) 1 2 shifted_integral_eq_one) ?_
    (ae_of_all _ fun _ => rfl)
    (isAdmissible_vickrey (m := 2) _ (by norm_num) SingleParameter.ae_densityLaw_mem_Icc)
  intro s _ t _ hst
  rw [shifted_virtualValue, shifted_virtualValue]
  linarith

/-! ### A discontinuous density on `[0, 2]`

The density `1/4` on `[0, 1]` and `3/4` on `(1, 2]` jumps at `1`. Its virtual value is
`2t - 4` up to `1` and `2t - 2` after `1`: it jumps up, so the distribution is regular. -/

/-- The step density. -/
noncomputable def stepDensity (t : ℝ) : ℝ := if t ≤ 1 then 1 / 4 else 3 / 4

theorem stepDensity_pos (t : ℝ) : 0 < stepDensity t := by
  unfold stepDensity
  split_ifs <;> norm_num

theorem monotone_stepDensity : Monotone stepDensity := by
  intro s t hst
  unfold stepDensity
  split_ifs with h1 h2 h2 <;> norm_num
  exact absurd (hst.trans h2) h1

theorem intervalIntegrable_stepDensity (u v : ℝ) :
    IntervalIntegrable stepDensity volume u v :=
  monotone_stepDensity.intervalIntegrable

theorem integral_stepDensity_of_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ s in (0 : ℝ)..t, stepDensity s = t / 4 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (1 / 4 : ℝ)) fun s hs => by
    rw [uIcc_of_le ht0] at hs
    simp [stepDensity, hs.2.trans ht1]]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  ring

theorem integral_stepDensity_of_lt {t : ℝ} (ht1 : 1 < t) :
    ∫ s in (0 : ℝ)..t, stepDensity s = 1 / 4 + 3 / 4 * (t - 1) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
    (intervalIntegrable_stepDensity _ _) (intervalIntegrable_stepDensity _ _),
    integral_stepDensity_of_le zero_le_one le_rfl]
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (3 / 4 : ℝ))
    (Filter.Eventually.of_forall fun s hs => by
      rw [uIoc_of_le ht1.le] at hs
      simp [stepDensity, not_le.2 hs.1])]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem stepDensity_integral_eq_one : ∫ t in (0 : ℝ)..2, stepDensity t = 1 := by
  rw [integral_stepDensity_of_lt (by norm_num)]
  norm_num

theorem step_virtualValue {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    virtualValue stepDensity 0 2 stepDensity_integral_eq_one t =
      if t ≤ 1 then 2 * t - 4 else 2 * t - 2 := by
  unfold virtualValue
  by_cases h1 : t ≤ 1
  · rw [integral_stepDensity_of_le ht.1 h1]
    simp only [stepDensity, h1, ↓reduceIte]
    field_simp
    ring
  · rw [integral_stepDensity_of_lt (not_le.1 h1)]
    simp only [stepDensity, h1, ↓reduceIte]
    field_simp
    ring

theorem step_regular :
    MonotoneOn (virtualValue stepDensity 0 2 stepDensity_integral_eq_one) (Icc 0 2) := by
  intro s hs t ht hst
  rw [step_virtualValue hs, step_virtualValue ht]
  split_ifs with h1 h2 h2 <;> linarith

/-- Bulow–Klemperer for the discontinuous step density, which the bounded-density theorem
does not cover. -/
example {n : ℕ} {p x : (Fin n → ℝ) → Fin n → ℝ}
    (hM : IsAdmissible (densityLaw stepDensity 0 2) 0 2 n p x) :
    ∫ t, ∑ i, x t i ∂(Measure.pi fun _ : Fin n => densityLaw stepDensity 0 2) ≤
      ∫ t, vickreyPrice t ∂(Measure.pi fun _ : Fin (n + 1) => densityLaw stepDensity 0 2) :=
  integral_sum_pay_le_integral_vickreyPrice_of_integrable le_rfl (by norm_num)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).1
      (intervalIntegrable_stepDensity 0 2))
    (ae_of_all _ stepDensity_pos) stepDensity_integral_eq_one
    (step_regular.mono Ioo_subset_Icc_self) (ae_of_all _ fun _ => rfl) hM

/-- The step density is not continuous on `[0, 2]`, so the bounded-density theorem does not
apply to it. -/
example : ¬ ContinuousOn stepDensity (Icc 0 2) := by
  intro hc
  have hcont := (hc 1 ⟨zero_le_one, by norm_num⟩).tendsto
  have hlim : Filter.Tendsto stepDensity (nhdsWithin 1 (Icc 0 2 ∩ Ioi 1)) (nhds (3 / 4)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp [stepDensity, not_le.2 hs.2]
  have h2 : Filter.Tendsto stepDensity (nhdsWithin 1 (Icc 0 2 ∩ Ioi 1)) (nhds (stepDensity 1)) :=
    hcont.mono_left (nhdsWithin_mono _ inter_subset_left)
  have hne : (nhdsWithin (1 : ℝ) (Icc 0 2 ∩ Ioi 1)).NeBot := by
    rw [show Icc (0 : ℝ) 2 ∩ Ioi 1 = Ioc 1 2 by
      ext s; simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]
      constructor
      · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
      · rintro ⟨h', h⟩; exact ⟨⟨by linarith, h⟩, h'⟩]
    exact left_nhdsWithin_Ioc_neBot (by norm_num)
  have := tendsto_nhds_unique h2 hlim
  simp [stepDensity] at this
  norm_num at this

/-! ### An unbounded virtual value: the density `2t` on `[0, 1]`

The virtual value `t - (1 - t^2) / (2t)` tends to `-∞` at `0`, so it has no nondecreasing
representative on the closed interval; it is nondecreasing on `(0, 1)`. -/

theorem linear_integral (t : ℝ) : ∫ s in (0 : ℝ)..t, 2 * s = t ^ 2 := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

theorem linear_integral_eq_one : ∫ t in (0 : ℝ)..1, (fun s => 2 * s) t = 1 := by
  simp only [linear_integral]
  norm_num

theorem linear_virtualValue (t : ℝ) :
    virtualValue (fun s => 2 * s) 0 1 linear_integral_eq_one t = t - (1 - t ^ 2) / (2 * t) := by
  unfold virtualValue
  rw [linear_integral]

theorem linear_regular :
    MonotoneOn (virtualValue (fun s => 2 * s) 0 1 linear_integral_eq_one) (Ioo 0 1) := by
  intro s hs t ht hst
  rw [linear_virtualValue, linear_virtualValue]
  have hs0 : 0 < s := hs.1
  have ht0 : 0 < t := ht.1
  have e1 : s - (1 - s ^ 2) / (2 * s) = 3 / 2 * s - 1 / (2 * s) := by field_simp; ring
  have e2 : t - (1 - t ^ 2) / (2 * t) = 3 / 2 * t - 1 / (2 * t) := by field_simp; ring
  rw [e1, e2]
  have h1 : 1 / (2 * t) ≤ 1 / (2 * s) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

/-- The virtual value of the density `2t` is unbounded below near `0`. -/
example (M : ℝ) : ∃ t ∈ Ioo (0 : ℝ) 1,
    virtualValue (fun s => 2 * s) 0 1 linear_integral_eq_one t < M := by
  set t : ℝ := min (1 / 2) (1 / (2 * (|M| + 1))) with ht
  have hM : 0 < |M| + 1 := by positivity
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have ht2 : t ≤ 1 / (2 * (|M| + 1)) := min_le_right _ _
  refine ⟨t, ⟨ht0, by linarith⟩, ?_⟩
  rw [linear_virtualValue]
  have hinv : |M| + 1 ≤ 1 / (2 * t) := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at ht2
    nlinarith
  have hmain : t - (1 - t ^ 2) / (2 * t) = 3 / 2 * t - 1 / (2 * t) := by field_simp; ring
  rw [hmain]
  have := neg_abs_le M
  linarith

/-- Bulow–Klemperer for the density `2t` on `[0, 1]`, whose virtual value is unbounded. -/
example {n : ℕ} {p x : (Fin n → ℝ) → Fin n → ℝ}
    (hM : IsAdmissible (densityLaw (fun s => 2 * s) 0 1) 0 1 n p x) :
    ∫ t, ∑ i, x t i ∂(Measure.pi fun _ : Fin n => densityLaw (fun s => 2 * s) 0 1) ≤
      ∫ t, vickreyPrice t
        ∂(Measure.pi fun _ : Fin (n + 1) => densityLaw (fun s => 2 * s) 0 1) := by
  refine integral_sum_pay_le_integral_vickreyPrice_of_integrable le_rfl one_pos
    ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc) ?_
    linear_integral_eq_one linear_regular (ae_of_all _ fun _ => rfl) hM
  filter_upwards [ae_restrict_mem measurableSet_Icc, Measure.ae_ne _ (0 : ℝ) |>
    ae_restrict_of_ae] with t ht ht0
  have : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  show 0 < 2 * t
  positivity

/-! ### A density changed at a null point

The uniform density on `[0, 1]` set to `0` at `1/2` is positive almost everywhere. Its virtual
value, with Lean's convention `x / 0 = 0`, is `1/2` at `1/2`, while the representative `2t - 1`
is `0` there: only the almost-everywhere class matters. -/

/-- The uniform density with a hole at `1/2`. -/
noncomputable def holeDensity (t : ℝ) : ℝ := if t = 1 / 2 then 0 else 1

theorem holeDensity_ae : ∀ᵐ t ∂(volume : Measure ℝ), holeDensity t = 1 := by
  filter_upwards [Measure.ae_ne volume (1 / 2 : ℝ)] with t ht
  simp only [holeDensity, ht, ↓reduceIte]

theorem hole_integral (t : ℝ) : ∫ s in (0 : ℝ)..t, holeDensity s = t := by
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (1 : ℝ))
    (holeDensity_ae.mono fun s hs _ => hs)]
  simp

theorem hole_integral_eq_one : ∫ t in (0 : ℝ)..1, holeDensity t = 1 := hole_integral 1

theorem hole_virtualValue_ne :
    virtualValue holeDensity 0 1 hole_integral_eq_one (1 / 2) ≠ 2 * (1 / 2) - 1 := by
  unfold virtualValue
  rw [hole_integral]
  simp [holeDensity]

/-- Bulow–Klemperer for the holed density, with the representative `2t - 1`. -/
example {n : ℕ} {p x : (Fin n → ℝ) → Fin n → ℝ}
    (hM : IsAdmissible (densityLaw holeDensity 0 1) 0 1 n p x) :
    ∫ t, ∑ i, x t i ∂(Measure.pi fun _ : Fin n => densityLaw holeDensity 0 1) ≤
      ∫ t, vickreyPrice t ∂(Measure.pi fun _ : Fin (n + 1) => densityLaw holeDensity 0 1) := by
  have hmeas : Measurable holeDensity :=
    Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
  refine integral_sum_pay_le_integral_vickreyPrice_of_integrable (ψ := fun t => 2 * t - 1) le_rfl
    one_pos (Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun t => by
      unfold holeDensity; split_ifs <;> norm_num))
    (ae_restrict_of_ae (holeDensity_ae.mono fun t ht => by rw [ht]; exact one_pos))
    hole_integral_eq_one (fun s _ t _ hst => by linarith) ?_ hM
  refine ae_restrict_of_ae (holeDensity_ae.mono fun t ht => ?_)
  unfold virtualValue
  rw [hole_integral, ht]
  ring

end MathlibExtTest.GameTheory.MechanismDesign.BulowKlempererIntegrable
