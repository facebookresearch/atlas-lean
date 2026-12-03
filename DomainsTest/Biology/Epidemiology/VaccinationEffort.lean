/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.VaccinationEffort
import Mathlib.Tactic.Linarith

/-! # Boundary checks for vaccination effort and terminal burden -/

public section

open Domains.Biology.Epidemiology.VaccinationEffort MeasureTheory Set

namespace DomainsTest.Biology.Epidemiology.VaccinationEffort

noncomputable section

/-- Zero uptake and an exhausted group send no first doses to susceptibles. -/
private theorem allocation_boundaries (r s n : ℝ) :
    susceptibleDoses 0 s n = 0 ∧ susceptibleDoses r s 0 = 0 ∧
      susceptibleDoses r 0 n = 0 := by simp [susceptibleDoses]

example (n x : ℝ) (hn : 0 < n) : standardDoses n 0 = 0 ∧ standardDoses n x < n := by
  constructor
  · simp [standardDoses]
  · unfold standardDoses
    nlinarith only [mul_pos hn (Real.exp_pos (-x))]

private def zeroModel : Model Unit where
  size _ := 1
  initialS _ := 1
  initialI _ := 0
  betaUU _ _ := 0
  betaUV _ _ := 0
  betaVU _ _ := 0
  betaVV _ _ := 0
  muU _ := 1
  muV _ := 1

private def baseline : Program Unit where
  rate _ _ := 0
  path _ _ := ⟨1, 0, 0, 0, 0, 0⟩
  removed _ := 0
  removedV _ := 0
  finalDoses _ := 0

example : zeroModel.Valid := by constructor <;> simp [zeroModel]

/-- In the disease-free, zero-rate boundary case the unchanged initial state satisfies all six
balances, at every time, including time zero. No numerical trajectory is used. -/
example : zeroModel.Solves baseline.rate baseline.path := by
  simp [Model.Solves, Balance, Mass.Nonnegative, zeroModel, baseline, susceptibleDoses, cumulative]

private theorem baseline_unique (x : ℝ → Unit → Mass) (hx : zeroModel.Solves baseline.rate x) :
    EqOn x baseline.path (Ici 0) := by
  rintro t ht
  funext g
  obtain ⟨hn, hs, hi, hr, hv, hj, hz⟩ := hx g
  have hs' := (hs t ht).2
  have hv' := (hv t ht).2
  have hi0 (r : ℝ) (hr₀ : 0 ≤ r) : (x r g).i = 0 := by
    have eq := (hi r hr₀).2
    simp [zeroModel] at eq
    have hneg : (∫ s in (0 : ℝ)..r, -(x s g).i) ≤ 0 := by
      rw [intervalIntegral.integral_neg, neg_nonpos]
      exact intervalIntegral.integral_nonneg hr₀ fun s h => (hn s h.1).2.1
    exact le_antisymm (eq.trans_le hneg) (hn r hr₀).2.1
  have hj0 (r : ℝ) (hr₀ : 0 ≤ r) : (x r g).iv = 0 := by
    have eq := (hj r hr₀).2
    simp [zeroModel] at eq
    have hneg : (∫ s in (0 : ℝ)..r, -(x s g).iv) ≤ 0 := by
      rw [intervalIntegral.integral_neg, neg_nonpos]
      exact intervalIntegral.integral_nonneg hr₀ fun s h => (hn s h.1).2.2.2.2.1
    exact le_antisymm (eq.trans_le hneg) (hn r hr₀).2.2.2.2.1
  have vanish (f : ℝ → ℝ) (hf : ∀ r ≥ 0, f r = 0) : cumulative f t = 0 := by
    unfold cumulative
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun r h => hf r (by
      rw [uIcc_of_le ht] at h; exact h.1)), intervalIntegral.integral_zero]
  have hr' := (hr t ht).2
  have hz' := (hz t ht).2
  simp [zeroModel, baseline, susceptibleDoses, cumulative] at hs' hv'
  simp [zeroModel, vanish _ hi0, vanish _ hj0] at hr' hz'
  have hi' := hi0 t ht
  have hj' := hj0 t ht
  cases hxt : x t g
  simp_all [baseline]

/-- The feasible class is inhabited, including both the unique-solution and terminal-limit
requirements, even with zero capacity and zero supply. -/
theorem exists_feasible_zero_resources : ∃ (m : Model Unit) (P : Program Unit),
    m.Valid ∧ Feasible m (fun _ => 0) (fun _ => 0) P := by
  refine ⟨zeroModel, baseline, by constructor <;> simp [zeroModel],
    ⟨?_, ?_, ?_, ?_, ?_, baseline_unique, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro g; simp [baseline]
  · intro g; exact ⟨0, fun t => (abs_zero (α := ℝ)).le⟩
  · intro g t _; exact le_rfl
  · intro g t _; simp [baseline, zeroModel, cumulative]
  · simp [Model.Solves, Balance, Mass.Nonnegative, baseline, zeroModel, susceptibleDoses,
      cumulative]
  · intro g; exact tendsto_const_nhds
  · intro g; exact tendsto_const_nhds
  · intro g
    change Filter.Tendsto (fun t : ℝ => ∫ _ in (0 : ℝ)..t, (0 : ℝ)) Filter.atTop (nhds 0)
    simpa only [intervalIntegral.integral_zero] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (0 : ℝ)) Filter.atTop (nhds 0))
  · intro t _; simp [baseline]
  · intro t _; simp [baseline, cumulative]

private def endpoint (a b : ℝ) : Program Unit :=
  { baseline with removed := fun _ => a, removedV := fun _ => b }

private def weights (k : ℝ) (hk : k ∈ Icc (0 : ℝ) 1) : Weights Unit :=
  ⟨fun _ => 1, fun _ => k, fun _ => le_rfl.trans zero_le_one, fun _ => hk⟩

/-- The severity endpoints retain precisely the unvaccinated count and all removals,
respectively, regardless of the split. -/
example (a b : ℝ) : burden (weights 0 ⟨le_rfl, zero_le_one⟩) (endpoint a b) = a ∧
    burden (weights 1 ⟨zero_le_one, le_rfl⟩) (endpoint a b) = a + b := by
  simp [burden, weights, endpoint]

/-- Strict improvement at an interior weight, even though the vaccinated removal component
is larger. This tests the terminal objective alone, not attainability of these records. -/
example (a b d k : ℝ) (hd : 0 < d) (hk : k ∈ Ioo (0 : ℝ) 1) :
    burden (weights k ⟨hk.1.le, hk.2.le⟩) (endpoint a (b + d)) <
      burden (weights k ⟨hk.1.le, hk.2.le⟩) (endpoint (a + d) b) := by
  simp only [burden, weights, endpoint, Finset.sum_const, Finset.card_univ, Fintype.card_unit,
    one_nsmul, one_mul]
  nlinarith only [mul_pos hd (sub_pos.mpr hk.2)]

/-- At contact with a flat supply curve, even unused delivery capacity cannot support a
positive aggregate rate in the maximal-effort rule. -/
example {A B χ : ℝ → ℝ} (h : Effort A B χ) {t : ℝ} (ht : 0 ≤ t)
    (hit : cumulative χ t = B t) (stock : derivWithin B (Ici 0) t = 0) : χ t = 0 := by
  rw [h.rule t ht, hit, ite_eq_right (lt_irrefl _), stock, min_eq_right (h.capacity_nonneg t ht)]

example {A B χ : ℝ → ℝ} (h : Effort A B χ) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : τ ≤ t)
    (hit : cumulative χ τ = 1) : min (cumulative χ t) 1 = 1 :=
  h.capped_eq_after hτ ht hit.ge

example {A B χ : ℝ → ℝ} (h : Effort A B χ) {t : ℝ} (ht : 0 ≤ t) :
    min (cumulative χ t) 0 = 0 := by
  apply h.capped_eq_after (τ := 0) le_rfl ht
  simp [cumulative]

end

end DomainsTest.Biology.Epidemiology.VaccinationEffort
