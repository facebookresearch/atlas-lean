/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.VaccinationPriority
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.NormNum

/-! # Boundary checks for cumulative vaccination and the rescaled burden -/

public section

open Domains.Biology.Epidemiology.VaccinationPriority Set Filter
open scoped Topology NNReal

namespace DomainsTest.Biology.Epidemiology.VaccinationPriority

-- A nonzero administrative schedule is used only to check the cutoff, not disease dynamics.
private def unitRate (_ : Fin 2) (_ : ℝ) : ℝ := 1

private theorem unitDoses (i : Fin 2) (t : ℝ) : doses (unitRate i) t = t := by
  simp [doses, unitRate]

example : redirect 0 1 unitRate 0 (1 / 2) = 2 ∧ redirect 0 1 unitRate 1 (1 / 2) = 0 := by
  norm_num [redirect, unitDoses, Fin.sum_univ_two, unitRate]

example : redirect 0 1 unitRate 0 1 = 0 ∧ redirect 0 1 unitRate 1 1 = 1 := by
  norm_num [redirect, unitDoses, Fin.sum_univ_two, unitRate]

-- Even exactly at the switch, the cumulative priority dose is the group size, not twice it.
example : doses (redirect 0 1 unitRate 0) (1 / 2) = 1 := by
  unfold doses
  calc
    _ = ∫ _ in (0 : ℝ)..(1 / 2), (2 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (by norm_num)] at hs
      have hle : (∑ j, doses (unitRate j) s) ≤ 1 := by
        simp only [Fin.sum_univ_two, unitDoses]
        linarith [hs.2]
      simp only [redirect, ite_eq_left hle, ↓reduceIte]
      norm_num [Fin.sum_univ_two, unitRate]
    _ = 1 := by norm_num

-- There is no positive availability when the rate cap is zero, regardless of positive stock.
example : doses (availableRate (fun _ => 0) (fun _ => 1)) 1 = 0 := by
  simp [availableRate, doses]

-- Fixing every background mass and a common unit total permits only one distinguished-group size.
-- Thus such normalizations at distinct sizes are not a nonvacuous asymptotic family.
example {ε δ : ℝ} (n : Fin 3 → ℝ) (hε : ε + ∑ i, n i = 1) (hδ : δ + ∑ i, n i = 1) :
    ε = δ := by linarith

private noncomputable def original (ε : ℝ) (_ : Unit) : FinalSize := ⟨ε.toNNReal, 0⟩
private noncomputable def reprioritized (ε : ℝ) (_ : Unit) : FinalSize := ⟨0, ε.toNNReal / 2⟩

-- When breakthrough counts move in the opposite direction, both endpoint advantages can
-- still be strictly positive. Exercise the two extreme relative weights as well as the interior.
example (k : ℝ) (hk : k ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), objective () ε (fun _ => 0) (fun _ => k) (reprioritized ε) <
      objective () ε (fun _ => 0) (fun _ => k) (original ε) := by
  apply eventually_objective_lt () _ _ _ _ hk (a := 1) (b := 1 / 2) (by norm_num) (by norm_num)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    simp [original, reprioritized, Real.coe_toNNReal _ hε.le]
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    simp [original, reprioritized, Real.coe_toNNReal _ hε.le]
    linarith
  · simp [background]

-- A witness independent of any disease model: one abstract group, unit administrative rate
-- up to size ε, and no doses after. At time one all capacity ε < 1 has been used.
private noncomputable def pulse (ε : ℝ) (_ : Unit) : ℝ → ℝ := (Iic ε).indicator (fun _ => 1)

private theorem pulse_doses {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    doses (pulse ε ()) t = min t ε := by
  by_cases h : t ≤ ε
  · rw [min_eq_left h]
    have heq : doses (pulse ε ()) t = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht] at hs
      exact indicator_of_mem (hs.2.trans h : s ≤ ε) _
    simpa using heq
  · rw [min_eq_right (le_of_not_ge h)]
    change (∫ s in (0 : ℝ)..t, indicator {s : ℝ | s ≤ ε} (fun _ => (1 : ℝ)) s) = ε
    rw [intervalIntegral.integral_indicator ⟨hε, le_of_not_ge h⟩]
    simp

private theorem pulse_feasible {ε : ℝ} (hε : 0 ≤ ε) :
    Feasible (fun _ : Unit => ε) (fun _ => 1) (fun _ => 1 + ε) (pulse ε) := by
  constructor
  · intro i t ht
    have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp
      (intervalIntegrable_const (μ := MeasureTheory.volume) (c := (1 : ℝ)))
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (h1.indicator measurableSet_Iic)
  · intro i t _
    simp [pulse, indicator_apply]; split <;> norm_num
  · intro t _
    simp [pulse, indicator_apply]; split <;> norm_num
  · intro t ht
    simp [pulse_doses hε ht]
  · intro i t ht
    simp [pulse_doses hε ht]

/-- Integral check only: the one-account pulse has used `ε` doses by time one when `0 < ε < 1`.
Its total shrinks with `ε`; the fixed-capacity production theorem is tested separately below. -/
theorem pulse_coverage_tendsTo_one :
    Tendsto (fun ε => doses (fun s => (Iic ε).indicator (fun _ => 1) s) 1 / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  change Tendsto (fun ε => doses (pulse ε ()) 1 / ε) (𝓝[>] 0) (𝓝 1)
  have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const zero_lt_one
  have heq : (fun ε => doses (pulse ε ()) 1 / ε) =ᶠ[𝓝[>] 0] fun _ => (1 : ℝ) := by
    filter_upwards [he, hlt] with ε hε hε'
    simp [pulse_doses hε.le zero_le_one, min_eq_right hε'.le, hε.ne']
  exact (tendsto_congr' heq).mpr tendsto_const_nhds

-- The same schedule is admissible even at size zero; its single nonzero point then has
-- zero cumulative dose. Feasibility uses integrals rather than a pointwise count.
example : Feasible (fun _ : Unit => (0 : ℝ)) (fun _ => 1) (fun _ => 1) (pulse 0) ∧
    doses (pulse 0 ()) 1 = 0 := by
  exact ⟨by simpa using pulse_feasible (ε := 0) le_rfl, by simp [pulse_doses]⟩

-- Two abstract accounts share a unit capacity during [0,1]. Their caps sum to one.
-- Cost counts total unused capacity at time one; it does not mention either account.
private def caps (ε : ℝ) (i : Bool) : ℝ := if i then ε else 1 - ε

private noncomputable def splitRate (q : Bool → ℝ) (i : Bool) (t : ℝ) : ℝ :=
  q i * pulse 1 () t

private theorem splitDoses (q : Bool → ℝ) (i : Bool) {t : ℝ} (ht : 0 ≤ t) :
    doses (splitRate q i) t = q i * min t 1 := by
  have h := pulse_doses (ε := 1) zero_le_one ht
  simpa [doses, splitRate, intervalIntegral.integral_const_mul] using congrArg (q i * ·) h

private theorem splitFeasible {N q : Bool → ℝ} (hq : ∀ i, 0 ≤ q i) (hc : ∀ i, q i ≤ N i)
    (hb : (∑ i, q i) ≤ 1) : Feasible N (fun _ => 1) (fun _ => 1) (splitRate q) := by
  have hP := pulse_feasible (ε := 1) zero_le_one
  constructor
  · intro i t ht
    exact (hP.integrable () t ht).const_mul (q i)
  · intro i t ht
    exact mul_nonneg (hq i) (hP.nonneg () t ht)
  · intro t ht
    have hp : pulse 1 () t ≤ 1 := by simpa using hP.rate t ht
    simpa only [splitRate, Finset.sum_mul] using
      (mul_le_mul_of_nonneg_right hb (hP.nonneg () t ht)).trans (by simpa only [one_mul] using hp)
  · intro t ht
    simp_rw [splitDoses q _ ht]
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right hb (le_min ht zero_le_one)).trans (by simp)
  · intro i t ht
    rw [splitDoses q _ ht]
    exact (mul_le_of_le_one_right (hq i) (min_le_right t 1)).trans (hc i)

private theorem available_at_one : doses (availableRate (fun _ => 1) (fun _ => 1)) 1 = 1 := by
  calc
    _ = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro s hs
      simp [availableRate, doses, hs.2]
    _ = 1 := by simp

private noncomputable def unspent (V : Bool → ℝ → ℝ) : ℝ := 1 - ∑ i, doses (V i) 1

-- Fully instantiate the fixed-time theorem. The total available and used is one, not ε.
-- Undercoverage forces unused capacity by the *other* account's cap, hence a strict cost gap.
example : Tendsto (fun ε => doses (splitRate (caps ε) true) 1 / ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const zero_lt_one
  apply tendsto_coverage_of_gap true (fun _ => 1) (fun _ => 1) caps (fun _ => unspent)
    (fun _ => 0) (fun ε => splitRate (caps ε)) zero_le_one
    (zero_lt_one.trans_eq available_at_one.symm)
  · exact Eventually.of_forall fun _ => rfl
  · filter_upwards [he, hlt] with ε hε hε'
    refine splitFeasible ?_ (fun _ => le_rfl) ?_
    · intro i
      cases i <;> simp [caps, hε.le, hε'.le]
    · simp [caps]
  · exact Eventually.of_forall fun ε => by simp [unspent, splitDoses, caps]
  · exact Eventually.of_forall fun ε => by simp [available_at_one, splitDoses, caps]
  · intro α hα w _
    filter_upwards [he] with ε hε
    intro V hV hdelay
    have hsmall := hdelay.1.trans (mul_lt_of_lt_one_left hε hα.2)
    have hother := hV.size false 1 zero_le_one
    simp only [caps, Bool.false_eq_true, ↓reduceIte] at hother
    simp only [unspent, Fintype.sum_bool]
    linarith

-- The delayed class is not empty: spending only the other account's share passes (31)
-- with fixed positive thresholds at every size below one half, and leaves positive cost.
example {ε : ℝ} (he : 0 < ε) (hlt : ε < 1 / 2) :
    let q : Bool → ℝ := fun i => if i then 0 else 1 - ε
    Feasible (caps ε) (fun _ => 1) (fun _ => 1) (splitRate q) ∧
      delayedCoverage true (1 / 2) 1 (1 / 2) ε (splitRate q) ∧ 0 < unspent (splitRate q) := by
  dsimp only
  constructor
  · apply splitFeasible
    · intro i
      cases i <;> simp [show ε ≤ 1 by linarith]
    · intro i
      cases i <;> simp [caps, he.le]
    · simp [he.le]
  · constructor
    · constructor
      · simp [splitDoses, he]
      · simp [splitDoses]; linarith
    · simp [unspent, splitDoses, he]

#print axioms Domains.Biology.Epidemiology.VaccinationPriority.Feasible.redirect
#print axioms Domains.Biology.Epidemiology.VaccinationPriority.eventually_objective_lt
#print axioms Domains.Biology.Epidemiology.VaccinationPriority.eventually_strict_gap
#print axioms Domains.Biology.Epidemiology.VaccinationPriority.tendsto_coverage_of_gap
#print axioms Domains.Biology.Epidemiology.VaccinationPriority.exists_optimal_coverage_limit

end DomainsTest.Biology.Epidemiology.VaccinationPriority
