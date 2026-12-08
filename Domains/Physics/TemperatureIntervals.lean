/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.ThermalBalances.HeatCascade
public import Mathlib.Data.Finset.Sort

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Temperature intervals from sensible heat streams

Finitely many sensible hot and cold streams induce shifted-temperature intervals: merged
shifted endpoints sorted in descending order give positive-width intervals, each stream's
sensible duty sums width times its capacity rate over its active intervals, and these widths
and active capacity rates supply a heat cascade whose hot and cold utility targets apply.

## References

- Dr. B. Mohanty, *Process Integration*, NPTEL course 103107094, Module 4, Lecture 13,
  *Problem Table Algorithm – 2nd Part*, shifted-temperature intervals and hot and cold utility
  targets.
  <https://archive.nptel.ac.in/content/storage2/courses/103107094/module4/lecture4/lecture4.pdf>
-/

open scoped BigOperators

namespace Domains.Physics

open Chemistry.HeatIntegration

-- Consecutive `getD` differences telescope over `Finset.Ico`.
private theorem sum_Ico_getD_sub (levels : List ℝ) (qb qa : ℕ) (hqb : qb ≤ qa) :
    ∑ k ∈ Finset.Ico qb qa, (levels.getD k 0 - levels.getD (k + 1) 0)
      = levels.getD qb 0 - levels.getD qa 0 := by
  have h : ∑ i ∈ Finset.range (qa - qb),
      (levels.getD (qb + i) 0 - levels.getD (qb + (i + 1)) 0)
      = levels.getD (qb + 0) 0 - levels.getD (qb + (qa - qb)) 0 :=
    Finset.sum_range_sub' (fun t => levels.getD (qb + t) 0) (qa - qb)
  rw [Nat.add_sub_cancel' hqb, Nat.add_zero] at h
  rw [Finset.sum_Ico_eq_sum_range]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Nat.add_assoc]

-- A stream duty telescopes over its active shifted-temperature intervals.
open Classical in
private theorem duty_eq_sum (levels : List ℝ) (hgt : levels.SortedGT)
    (a b C : ℝ) (hab : a < b) (ha : a ∈ levels) (hb : b ∈ levels) :
    C * (b - a) = ∑ i ∈ Finset.univ.filter
        (fun i : Fin (levels.length - 1) =>
          a ≤ levels.getD (i.val + 1) 0 ∧ levels.getD i.val 0 ≤ b),
      (levels.getD i.val 0 - levels.getD (i.val + 1) 0) * C := by
  obtain ⟨qa, hqa⟩ := List.mem_iff_get.mp ha
  obtain ⟨qb, hqb⟩ := List.mem_iff_get.mp hb
  have hlt : qb < qa := by
    by_contra hcon
    have hle : qa ≤ qb := le_of_not_gt hcon
    have hle2 := hgt.strictAnti_get.antitone hle
    rw [hqb, hqa] at hle2
    exact absurd hle2 (not_le_of_gt hab)
  have hqbqa : qb.val ≤ qa.val := le_of_lt hlt
  have hchar : ∀ i : Fin (levels.length - 1),
      (a ≤ levels.getD (i.val + 1) 0 ∧ levels.getD i.val 0 ≤ b)
        ↔ (qb.val ≤ i.val ∧ i.val + 1 ≤ qa.val) := by
    intro i
    have hilt : i.val < levels.length - 1 := i.isLt
    have hi0 : i.val < levels.length := by omega
    have hi1 : i.val + 1 < levels.length := by omega
    have e0 : levels.getD i.val 0 = levels.get ⟨i.val, hi0⟩ :=
      List.getD_eq_get levels 0 ⟨i.val, hi0⟩
    have e1 : levels.getD (i.val + 1) 0 = levels.get ⟨i.val + 1, hi1⟩ :=
      List.getD_eq_get levels 0 ⟨i.val + 1, hi1⟩
    rw [e0, e1]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · by_contra hcon
        have hlt2 : (⟨i.val, hi0⟩ : Fin levels.length) < qb := lt_of_not_ge hcon
        have hlt3 := hgt.strictAnti_get hlt2
        rw [hqb] at hlt3
        exact absurd hlt3 (not_lt_of_ge h.2)
      · by_contra hcon
        have hlt2 : qa < (⟨i.val + 1, hi1⟩ : Fin levels.length) := lt_of_not_ge hcon
        have hlt3 := hgt.strictAnti_get hlt2
        rw [hqa] at hlt3
        exact absurd hlt3 (not_lt_of_ge h.1)
    · intro h
      have hle1 : qb ≤ (⟨i.val, hi0⟩ : Fin levels.length) := h.1
      have hle2 : (⟨i.val + 1, hi1⟩ : Fin levels.length) ≤ qa := h.2
      have g1 := hgt.strictAnti_get.antitone hle1
      have g2 := hgt.strictAnti_get.antitone hle2
      rw [hqb] at g1
      rw [hqa] at g2
      exact ⟨g2, g1⟩
  have hfactor : (∑ i ∈ Finset.univ.filter
        (fun i : Fin (levels.length - 1) =>
          a ≤ levels.getD (i.val + 1) 0 ∧ levels.getD i.val 0 ≤ b),
      (levels.getD i.val 0 - levels.getD (i.val + 1) 0) * C)
      = C * ∑ i ∈ Finset.univ.filter
        (fun i : Fin (levels.length - 1) =>
          a ≤ levels.getD (i.val + 1) 0 ∧ levels.getD i.val 0 ≤ b),
        (levels.getD i.val 0 - levels.getD (i.val + 1) 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hsum : (∑ i ∈ Finset.univ.filter
        (fun i : Fin (levels.length - 1) =>
          a ≤ levels.getD (i.val + 1) 0 ∧ levels.getD i.val 0 ≤ b),
      (levels.getD i.val 0 - levels.getD (i.val + 1) 0))
      = levels.getD qb.val 0 - levels.getD qa.val 0 := by
    refine Eq.trans (Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_)
      (sum_Ico_getD_sub levels qb.val qa.val hqbqa)
    · intro a_ ha_
      have hmem := (hchar a_).mp (Finset.mem_filter.mp ha_).2
      exact Finset.mem_Ico.mpr ⟨hmem.1, by omega⟩
    · intro a₁ _ a₂ _ h
      exact Fin.ext h
    · intro k hk
      rw [Finset.mem_Ico] at hk
      have hqa2 : qa.val < levels.length := qa.isLt
      have hkn : k < levels.length - 1 := by omega
      refine ⟨⟨k, hkn⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hval : (⟨k, hkn⟩ : Fin (levels.length - 1)).val = k := rfl
      exact (hchar ⟨k, hkn⟩).mpr ⟨hk.1, by omega⟩
    · intro a_ _
      rfl
  have eqb : levels.getD qb.val 0 = b := by
    have h : levels.getD qb.val 0 = levels.get qb := List.getD_eq_get levels 0 qb
    rw [hqb] at h
    exact h
  have eqa : levels.getD qa.val 0 = a := by
    have h : levels.getD qa.val 0 = levels.get qa := List.getD_eq_get levels 0 qa
    rw [hqa] at h
    exact h
  rw [hfactor, hsum, eqb, eqa]

open Classical in
/-- Finitely many sensible hot and cold streams have positive constant capacity-flow rates,
hot supply above target, and cold target above supply. Temperatures use one common scale and
capacity-flow rates use compatible units. For a positive minimum approach `ΔTmin`, shift both
hot endpoints down and both cold endpoints up by `ΔTmin / 2`. Collect exactly these shifted
endpoints in a finite set, merging repetitions, and sort them in descending order. Consecutive
levels give positive-width intervals; a stream is active when the entire interval lies in its
shifted temperature range. Its original sensible duty is the sum of width times its capacity
rate over all its active intervals.

These widths and sums of active hot and cold capacity rates supply `HeatCascade`, with interval
surplus equal to width times hot minus cold capacity rate. Its `minimumHotUtility` is the least
nonnegative input keeping every boundary residual nonnegative, as in
`HeatCascade.isLeast_feasible_hot_utility`; its `coldUtility` is the nonnegative bottom residual
at that input. This model includes neither latent heat nor losses. Cascade feasibility does
not assert existence of a synthesized exchanger network.

Either stream family may be empty. If both are empty, there are no levels or intervals and the
existing empty cascade applies. The default in `getD` is never used for an interval endpoint.

Source: Dr. B. Mohanty, *Process Integration*, NPTEL course 103107094, Module 4, Lecture 13,
*Problem Table Algorithm – 2nd Part*, shifted-temperature intervals and hot and cold utility
targets.
<https://archive.nptel.ac.in/content/storage2/courses/103107094/module4/lecture4/lecture4.pdf> -/
public theorem heatStreams_temperatureIntervals
    (h c : ℕ) (hotSupply hotTarget hotCapacity : Fin h → ℝ)
    (coldSupply coldTarget coldCapacity : Fin c → ℝ) (ΔTmin : ℝ)
    (hΔ : 0 < ΔTmin)
    (hHotTemperatures : ∀ j, hotTarget j < hotSupply j)
    (hColdTemperatures : ∀ j, coldSupply j < coldTarget j)
    (hHotCapacity : ∀ j, 0 < hotCapacity j)
    (hColdCapacity : ∀ j, 0 < coldCapacity j) :
    let endpoints : Finset ℝ :=
      (Finset.univ.image fun j => hotSupply j - ΔTmin / 2) ∪
      (Finset.univ.image fun j => hotTarget j - ΔTmin / 2) ∪
      (Finset.univ.image fun j => coldSupply j + ΔTmin / 2) ∪
      (Finset.univ.image fun j => coldTarget j + ΔTmin / 2)
    let levels : List ℝ := endpoints.sort (· ≥ ·)
    let n : ℕ := levels.length - 1
    let upper : Fin n → ℝ := fun i => levels.getD i.val 0
    let lower : Fin n → ℝ := fun i => levels.getD (i.val + 1) 0
    let width : Fin n → ℝ := fun i => upper i - lower i
    let hotActive : Fin n → Fin h → Prop := fun i j =>
      hotTarget j - ΔTmin / 2 ≤ lower i ∧ upper i ≤ hotSupply j - ΔTmin / 2
    let coldActive : Fin n → Fin c → Prop := fun i j =>
      coldSupply j + ΔTmin / 2 ≤ lower i ∧ upper i ≤ coldTarget j + ΔTmin / 2
    let hotRate : Fin n → ℝ := fun i => ∑ j ∈ Finset.univ.filter (hotActive i), hotCapacity j
    let coldRate : Fin n → ℝ := fun i => ∑ j ∈ Finset.univ.filter (coldActive i), coldCapacity j
    levels.toFinset = endpoints ∧ levels.SortedGT ∧
    (∀ i : Fin n, 0 < width i) ∧
    (∀ j : Fin h, hotCapacity j * (hotSupply j - hotTarget j) =
      ∑ i ∈ Finset.univ.filter (fun i => hotActive i j), width i * hotCapacity j) ∧
    (∀ j : Fin c, coldCapacity j * (coldTarget j - coldSupply j) =
      ∑ i ∈ Finset.univ.filter (fun i => coldActive i j), width i * coldCapacity j) ∧
    ∃ cascade : HeatCascade n,
      cascade.width = width ∧ cascade.hotCapacityFlow = hotRate ∧
      cascade.coldCapacityFlow = coldRate ∧
      (∀ (Q : ℝ) (k : Fin (n + 1)), cascade.residual Q k =
        Q + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val),
          width i * (hotRate i - coldRate i)) ∧
      IsLeast {Q : ℝ | 0 ≤ Q ∧ ∀ k : Fin (n + 1), 0 ≤ cascade.residual Q k}
        cascade.minimumHotUtility ∧
      cascade.coldUtility = cascade.residual cascade.minimumHotUtility (Fin.last n) ∧
      0 ≤ cascade.coldUtility := by
  intro endpoints levels n upper lower width hotActive coldActive hotRate coldRate
  have _ := hΔ
  have hlevels : levels = endpoints.sort (· ≥ ·) := rfl
  have hmem : levels.toFinset = endpoints := by
    rw [hlevels]
    exact Finset.sort_toFinset endpoints (· ≥ ·)
  have hgt : levels.SortedGT := Finset.sortedGT_sort endpoints
  have hwidth : ∀ i : Fin n, 0 < width i := by
    intro i
    have hilt : i.val < levels.length - 1 := i.isLt
    have hi0 : i.val < levels.length := by omega
    have hi1 : i.val + 1 < levels.length := by omega
    have hlt : levels.getD (i.val + 1) 0 < levels.getD i.val 0 := by
      have e0 : levels.getD i.val 0 = levels.get ⟨i.val, hi0⟩ :=
        List.getD_eq_get levels 0 ⟨i.val, hi0⟩
      have e1 : levels.getD (i.val + 1) 0 = levels.get ⟨i.val + 1, hi1⟩ :=
        List.getD_eq_get levels 0 ⟨i.val + 1, hi1⟩
      rw [e0, e1]
      have hfin : (⟨i.val, hi0⟩ : Fin levels.length) < ⟨i.val + 1, hi1⟩ :=
        Nat.lt_succ_self _
      exact hgt.strictAnti_get hfin
    exact sub_pos.mpr hlt
  have hdutyH : ∀ j : Fin h, hotCapacity j * (hotSupply j - hotTarget j) =
      ∑ i ∈ Finset.univ.filter (fun i => hotActive i j), width i * hotCapacity j := by
    intro j
    have hab : hotTarget j - ΔTmin / 2 < hotSupply j - ΔTmin / 2 :=
      sub_lt_sub_right (hHotTemperatures j) _
    have ha : hotTarget j - ΔTmin / 2 ∈ levels := by
      rw [← List.mem_toFinset, hmem]
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have hb : hotSupply j - ΔTmin / 2 ∈ levels := by
      rw [← List.mem_toFinset, hmem]
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have hduty := duty_eq_sum levels hgt (hotTarget j - ΔTmin / 2)
      (hotSupply j - ΔTmin / 2) (hotCapacity j) hab ha hb
    have hsub : (hotSupply j - ΔTmin / 2) - (hotTarget j - ΔTmin / 2)
        = hotSupply j - hotTarget j := by ring
    rw [hsub] at hduty
    exact hduty
  have hdutyC : ∀ j : Fin c, coldCapacity j * (coldTarget j - coldSupply j) =
      ∑ i ∈ Finset.univ.filter (fun i => coldActive i j), width i * coldCapacity j := by
    intro j
    have hab : coldSupply j + ΔTmin / 2 < coldTarget j + ΔTmin / 2 :=
      add_lt_add_left (hColdTemperatures j) _
    have ha : coldSupply j + ΔTmin / 2 ∈ levels := by
      rw [← List.mem_toFinset, hmem]
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have hb : coldTarget j + ΔTmin / 2 ∈ levels := by
      rw [← List.mem_toFinset, hmem]
      apply Finset.mem_union_right
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have hduty := duty_eq_sum levels hgt (coldSupply j + ΔTmin / 2)
      (coldTarget j + ΔTmin / 2) (coldCapacity j) hab ha hb
    have hsub : (coldTarget j + ΔTmin / 2) - (coldSupply j + ΔTmin / 2)
        = coldTarget j - coldSupply j := by ring
    rw [hsub] at hduty
    exact hduty
  have hhot_nonneg : ∀ i, 0 ≤ hotRate i :=
    fun i => Finset.sum_nonneg fun j _ => (hHotCapacity j).le
  have hcold_nonneg : ∀ i, 0 ≤ coldRate i :=
    fun i => Finset.sum_nonneg fun j _ => (hColdCapacity j).le
  let cascade : HeatCascade n := ⟨width, hotRate, coldRate, hwidth, hhot_nonneg, hcold_nonneg⟩
  have hleast : IsLeast {Q : ℝ | 0 ≤ Q ∧ ∀ k : Fin (n + 1), 0 ≤ cascade.residual Q k}
      cascade.minimumHotUtility :=
    cascade.isLeast_feasible_hot_utility
  exact ⟨hmem, hgt, hwidth, hdutyH, hdutyC, cascade, rfl, rfl, rfl, fun Q k => rfl, hleast, rfl,
    hleast.1.2 (Fin.last n)⟩

end Domains.Physics
