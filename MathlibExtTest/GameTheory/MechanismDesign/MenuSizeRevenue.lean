/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open scoped ENNReal NNReal
open MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue

-- A minimal client can use the arbitrary-law supremum bound without any measure assumptions.
example (μ : Measure (Valuation (Fin 2))) (m : ℕ) :
    menuRevenue μ m ≤ (m : ℝ≥0∞) * bundleRevenue μ := menuRevenue_le μ m

example (μ : Measure (Valuation (Fin 2))) : menuRevenue μ 1 = bundleRevenue μ :=
  menuRevenue_one μ

-- Posting price 1 selects the paid option at zero surplus, and opts out above the buyer's value.
example : (postedBundle 1).select (axisValue 0 1) = some (bundleOffer 1) := by
  norm_num [postedBundle, bundleValue, axisValue, Fin.sum_univ_two]

example : (postedBundle 2).select (axisValue 0 1) = none := by
  norm_num [postedBundle, bundleValue, axisValue, Fin.sum_univ_two]

example : (postedBundle (ι := Fin 2) 1).offers.card = 1 := by simp [postedBundle]

private noncomputable def infiniteMass : Measure (Valuation (Fin 2)) :=
  (∞ : ℝ≥0∞) • Measure.dirac (axisValue 0 1)

-- No finite-revenue precondition: even if the benchmark is infinite, zero entries still earn zero.
private theorem bundleRevenue_infiniteMass : bundleRevenue infiniteMass = ∞ := by
  apply top_unique
  refine le_iSup_of_le (1 : ℝ≥0) ?_
  simp [infiniteMass, postedRevenue, bundleValue, axisValue, Fin.sum_univ_two]

example : menuRevenue infiniteMass 0 = 0 := by
  exact bot_unique (by simpa using menuRevenue_le infiniteMass 0)

example : menuRevenue infiniteMass 1 = ∞ :=
  (menuRevenue_one infiniteMass).trans bundleRevenue_infiniteMass

-- The strict separation is a counterexample to replacing the coefficient by one.
example : bundleRevenue (twoAxisLaw 3) < menuRevenue (twoAxisLaw 3) 2 := by
  have h : (1 : ℝ≥0) ≤ 3 := by norm_num
  rw [bundleRevenue_twoAxisLaw 3 h, menuRevenue_twoAxisLaw 3 h, ← ENNReal.coe_one]
  exact ENNReal.coe_lt_coe.mpr (by norm_num)

example : menuRevenue (twoAxisLaw 3) 2 = ((3 / 2 : ℝ≥0) : ℝ≥0∞) := by
  rw [menuRevenue_twoAxisLaw 3 (by norm_num)]
  congr 1
  norm_num

example : IsProbabilityMeasure (twoAxisLaw 3) := twoAxisLaw_isProbabilityMeasure 3

-- The two positive-coordinate events individually have positive mass but never co-occur.
example :
    twoAxisLaw 3 {v | 0 < v 0 ∧ 0 < v 1} ≠
      twoAxisLaw 3 {v | 0 < v 0} * twoAxisLaw 3 {v | 0 < v 1} := by
  classical
  norm_num [twoAxisLaw, axisValue]

private def unitOffer (i : Fin 2) : Offer (Fin 2) where
  allocation := axisValue i 1
  allocation_le_one j := by
    by_cases h : j = i <;> simp [axisValue, h]
  price := 1

-- Equal price does not identify different allocation offers or reduce the menu count.
open scoped Classical in
example : ({unitOffer 0, unitOffer 1} : Finset _).card = 2 ∧
    (({unitOffer 0, unitOffer 1} : Finset _).image Offer.price).card = 1 := by
  have h : unitOffer 0 ≠ unitOffer 1 := by
    intro he
    have he' := congrArg (fun e : Offer (Fin 2) => e.allocation 0) he
    norm_num [unitOffer, axisValue] at he'
  constructor
  · simp [h]
  · simp [unitOffer]

-- A realized menu exists for any finite offer set.
open scoped Classical in
example : ∃ M : Menu (Fin 2), M.offers = {unitOffer 0, outsideOffer} :=
  exists_menu_with_offers _

-- At zero surplus the paid offer, the free empty offer and opting out all maximize utility.
-- Every realized menu on these offers picks the paid offer: the highest price wins the tie.
open scoped Classical in
private theorem select_unitOffer (M : Menu (Fin 2)) (hM : M.offers = {unitOffer 0, outsideOffer}) :
    M.select (axisValue 0 1) = some (unitOffer 0) := by
  have hc := M.isChoice (axisValue 0 1)
  rw [hM] at hc
  have h := hc.2 (some (unitOffer 0)) (by simp [Available])
  rcases hs : M.select (axisValue 0 1) with _ | e
  · rw [hs] at h
    norm_num [utility, price, unitOffer, axisValue, Fin.sum_univ_two] at h
  · have he := hc.1
    rw [hs] at he h
    change e ∈ ({unitOffer 0, outsideOffer} : Finset _) at he
    rcases Finset.mem_insert.mp he with rfl | he
    · rfl
    · rw [Finset.mem_singleton.mp he] at h
      norm_num [utility, price, unitOffer, outsideOffer, axisValue, Fin.sum_univ_two] at h

-- Such a menu is deterministic. Compression keeps the selected paid offer and removes the
-- explicitly listed outside-equivalent offer.
open scoped Classical in
example (M : Menu (Fin 2)) (hM : M.offers = {unitOffer 0, outsideOffer}) :
    M.IsDeterministic ∧ M.compress.offers = {unitOffer 0} := by
  have hne : unitOffer 0 ≠ outsideOffer := by
    intro he
    have h := congrArg Offer.price he
    norm_num [unitOffer, outsideOffer] at h
  constructor
  · intro e he i
    rw [hM] at he
    rcases Finset.mem_insert.mp he with rfl | he
    · by_cases h : i = 0 <;> simp [unitOffer, axisValue, h]
    · simp [Finset.mem_singleton.mp he, outsideOffer]
  · ext e
    simp only [Menu.compress, hM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h, _⟩
      · rfl
      · exact absurd rfl h
    · rintro rfl
      exact ⟨Or.inl rfl, hne, _, select_unitOffer M hM⟩

example (μ : Measure (Valuation (Fin 2))) :
    deterministicRevenue μ ≤ 3 * bundleRevenue μ := by
  simpa using deterministicRevenue_le μ

example (M : Menu (Fin 2)) (μ : Measure (Valuation (Fin 2))) (S : Finset (Valuation (Fin 2)))
    (h : ∀ᵐ v ∂μ, v ∈ S) : ∃ N : Menu (Fin 2), N.offers.card ≤ S.card ∧ N.revenue μ = M.revenue μ :=
  M.exists_compress_of_ae_mem μ S h
