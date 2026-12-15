/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Limits of events whose membership stabilizes -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

-- Constant probability through an almost-sure stabilizing limit. If membership in measurable
-- events of equal mass eventually agrees almost surely with membership in a limiting event, the
-- limiting event has the same mass. The limiting event need not be given as measurable.
--
-- Source: derived here using a measurable liminf and dominated convergence of indicators.
theorem measure_eq_const_of_ae_eventually_mem_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : ℕ → Set Ω} {A : Set Ω} {c : ℝ≥0∞}
    (hm : ∀ n, MeasurableSet (E n)) (hc : ∀ n, P (E n) = c)
    (h : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ E n ↔ ω ∈ A) : P A = c := by
  let S := ⋃ m : ℕ, ⋂ k : ℕ, E (m + k)
  have hS : MeasurableSet S := MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun _ ↦ hm _
  have hSA : S =ᵐ[P] A := by
    filter_upwards [h] with ω hω
    obtain ⟨m, hm'⟩ := eventually_atTop.mp hω
    constructor
    · intro hs
      obtain ⟨p, hp⟩ := mem_iUnion.mp hs
      have he : ω ∈ E (m + p) := by
        simpa only [Nat.add_comm] using (mem_iInter.mp hp) m
      exact (hm' (m + p) (by omega)).mp he
    · intro ha
      exact mem_iUnion.mpr ⟨m, mem_iInter.mpr fun k ↦ (hm' (m + k) (by omega)).mpr ha⟩
  let f (n : ℕ) := (E n).indicator (fun _ : Ω ↦ (1 : ℝ))
  let g := S.indicator (fun _ : Ω ↦ (1 : ℝ))
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)) := by
    filter_upwards [h, hSA] with ω hω hSω
    apply tendsto_const_nhds.congr'
    filter_upwards [hω] with n hn
    by_cases ha : ω ∈ A
    · simp [f, g, hn.mpr ha, hSω.mpr ha]
    · have hne : ω ∉ E n := fun he ↦ ha (hn.mp he)
      have hns : ω ∉ S := fun hs ↦ ha (hSω.mp hs)
      simp [f, g, hne, hns]
  have hconv := tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
    (fun n ↦ (measurable_const.indicator (hm n)).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ Eventually.of_forall fun ω ↦ ?_) hlim
  · have he (n : ℕ) : (∫ ω, f n ω ∂P) = c.toReal := by
      change (∫ ω, (E n).indicator (fun _ ↦ (1 : ℝ)) ω ∂P) = c.toReal
      rw [integral_indicator (hm n), setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, hc]
    have hs : (∫ ω, g ω ∂P) = (P S).toReal := by
      change (∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) = (P S).toReal
      rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    change Tendsto (fun n ↦ ∫ ω, f n ω ∂P) atTop (𝓝 (∫ ω, g ω ∂P)) at hconv
    simp only [he, hs] at hconv
    have hreal := tendsto_nhds_unique hconv tendsto_const_nhds
    rw [← measure_congr hSA]
    exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top P S)
      ((hc 0) ▸ measure_ne_top P (E 0)) |>.mp hreal
  · by_cases hw : ω ∈ E n <;> simp [hw]

-- Choose the eventual value of an integer-valued observation, or zero if it never stabilizes.
@[nolint docBlame] noncomputable def stableNat {Ω : Type*} (f : ℕ → Ω → ℕ) (ω : Ω) : ℕ := by
  classical
  exact if h : ∃ k, ∀ᶠ n in atTop, f n ω = k then Classical.choose h else 0

lemma stableNat_eq {Ω : Type*} {f : ℕ → Ω → ℕ} {ω : Ω} {k : ℕ}
    (h : ∀ᶠ n in atTop, f n ω = k) : stableNat f ω = k := by
  let hp := show ∃ j, ∀ᶠ n in atTop, f n ω = j from ⟨k, h⟩
  unfold stableNat
  rw [dite_eq_left hp]
  obtain ⟨n, hn, hkn⟩ := ((Classical.choose_spec hp).and h).exists
  exact hn.symm.trans hkn

private lemma measurableSet_stableNatAt {Ω : Type*} [MeasurableSpace Ω]
    {f : ℕ → Ω → ℕ} (hf : ∀ n, Measurable (f n)) (k : ℕ) :
    MeasurableSet {ω | ∀ᶠ n in atTop, f n ω = k} := by
  have he : {ω | ∀ᶠ n in atTop, f n ω = k} = ⋃ m : ℕ, ⋂ j : ℕ, (f (m + j)) ⁻¹' {k} := by
    ext ω
    constructor
    · intro hw
      obtain ⟨m, hm⟩ := eventually_atTop.mp hw
      exact mem_iUnion.mpr ⟨m, mem_iInter.mpr fun j ↦ hm (m + j) (by omega)⟩
    · intro hw
      obtain ⟨m, hm⟩ := mem_iUnion.mp hw
      refine eventually_atTop.mpr ⟨m, fun n hmn ↦ ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
      exact mem_iInter.mp hm j
  rw [he]
  exact MeasurableSet.iUnion fun m ↦ MeasurableSet.iInter fun j ↦
    (hf (m + j)) (measurableSet_singleton k)

lemma measurable_stableNat {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℕ}
    (hf : ∀ n, Measurable (f n)) : Measurable (stableNat f) := by
  apply measurable_to_countable
  intro ω
  let k := stableNat f ω
  let Nothing := (⋃ v : ℕ, {x | ∀ᶠ n in atTop, f n x = v})ᶜ
  have hNothing : MeasurableSet (Nothing : Set Ω) :=
    (MeasurableSet.iUnion (measurableSet_stableNatAt hf)).compl
  let Default := if k = 0 then (Nothing : Set Ω) else ∅
  have hD : MeasurableSet Default := by
    by_cases hk : k = 0 <;> simp [Default, hk, hNothing]
  have he : stableNat f ⁻¹' {k} = {x | ∀ᶠ n in atTop, f n x = k} ∪ Default := by
    ext x
    have hn : x ∈ (Nothing : Set Ω) ↔ ¬ ∃ v, ∀ᶠ n in atTop, f n x = v := by simp [Nothing]
    by_cases hex : ∃ v, ∀ᶠ n in atTop, f n x = v
    · have hdef : x ∉ Default := by
        by_cases hk : k = 0
        · dsimp only [Default]
          rw [ite_eq_left hk]
          exact fun hmem ↦ (hn.mp hmem) hex
        · dsimp only [Default]
          rw [ite_eq_right hk]
          simp
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_ofPred_eq, hdef, or_false]
      constructor
      · intro h
        obtain ⟨v, hv⟩ := hex
        have hvk : v = k := (stableNat_eq hv).symm.trans h
        simpa only [hvk] using hv
      · exact stableNat_eq
    · have hd : stableNat f x = 0 := by unfold stableNat; exact dite_eq_right hex
      have hne : ¬ ∀ᶠ n in atTop, f n x = k := fun h ↦ hex ⟨k, h⟩
      change stableNat f x = k ↔ (∀ᶠ n in atTop, f n x = k) ∨ x ∈ Default
      rw [hd]
      by_cases hk : k = 0
      · have hm : x ∈ Default := by
          dsimp only [Default]
          rw [ite_eq_left hk]
          exact hn.mpr hex
        simp only [hk, hm, or_true]
      · have hno : x ∉ Default := by
          dsimp only [Default]
          rw [ite_eq_right hk]
          simp
        simp only [Ne.symm hk, hne, hno, or_false]
  change MeasurableSet (stableNat f ⁻¹' {k})
  rw [he]
  exact (measurableSet_stableNatAt hf k).union hD

end ProbabilityTheory
