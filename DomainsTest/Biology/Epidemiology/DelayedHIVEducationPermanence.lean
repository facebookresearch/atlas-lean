/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.DelayedHIVEducationPermanence
import Mathlib.Tactic.NormNum

/-!
# Tests for permanence of the delayed HIV/AIDS model

The tests derive corollaries of both conclusions of `permanence`: the infected class of every
admissible solution with a positive history does not tend to zero, its eventual lower bound
`m` is uniform, and every positive equilibrium in the phase set has infected level at least
`m` and at least the threshold level `μ (β₀ - 𝒟₀) / (𝒟₀ (β₀ + (q / η) γ))`. Concrete
examples use the endemic equilibrium `(1, 1/2, 1/2, 1, 1)` of a parameter set with
`β₀ > 𝒟₀`, without delay and with delay two, whose threshold level is `3 / 8`.

## References

* D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
  education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, Theorem 1.6, and Section 5,
  Lemma 5.1.
-/

open Filter Set Topology Domains.Biology.Epidemiology.DelayedHIVEducation
open WantedExt.Biology.Epidemiology.DelayedHIVEducationWanted

namespace DomainsTest.Biology.Epidemiology.DelayedHIVEducationPermanence

/-- The first conclusion: the infected class does not die out. -/
private theorem not_tendsto_zero (p : Params) (hp : p.Admissible) (hβ₁ : p.β₁ ≤ p.β₀)
    (hβ₂ : p.β₂ ≤ p.β₀) (h : p.D₀ < p.β₀) {S₀ S₁ S₂ Z I : ℝ → ℝ}
    (hx : p.IsSolution S₀ S₁ S₂ Z I) (h0 : p.InPhaseSet (S₀ 0) (S₁ 0) (S₂ 0) (Z 0) I)
    (hS : 0 < S₀ 0) (hI : ∀ θ ∈ Icc (-p.u) 0, 0 < I θ) : ¬Tendsto I atTop (𝓝 0) := by
  obtain ⟨m, hm, hperm⟩ := permanence p hp hβ₁ hβ₂ h
  intro hlim
  have hev := (hperm S₀ S₁ S₂ Z I hx h0 hS hI).1
  obtain ⟨t, ht, ht'⟩ := (hev.and (hlim.eventually (gt_mem_nhds hm))).exists
  exact absurd (ht.trans_lt ht') (lt_irrefl m)

/-- Both conclusions at a positive equilibrium: its infected level is at least the uniform
lower bound and at least the threshold level. -/
private theorem equilibrium_level (p : Params) (hp : p.Admissible) (hβ₁ : p.β₁ ≤ p.β₀)
    (hβ₂ : p.β₂ ≤ p.β₀) (h : p.D₀ < p.β₀) :
    ∃ m > 0, ∀ s₀ s₁ s₂ z i : ℝ, p.IsEquilibrium s₀ s₁ s₂ z i →
      p.InPhaseSet s₀ s₁ s₂ z (fun _ => i) → 0 < s₀ → 0 < i →
        m ≤ i ∧ p.μ * (p.β₀ - p.D₀) / (p.D₀ * (p.β₀ + p.q / p.η * p.γ)) ≤ i := by
  obtain ⟨m, hm, hperm⟩ := permanence p hp hβ₁ hβ₂ h
  refine ⟨m, hm, fun s₀ s₁ s₂ z i heq h0 hs hi => ?_⟩
  have hsol := (p.isSolution_const_iff s₀ s₁ s₂ z i).mpr heq
  have key := hperm _ _ _ _ _ hsol h0 hs (fun _ _ => hi)
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht⟩ := key.1.exists
    exact ht
  · refine le_of_forall_pos_lt_add fun δ hδ => ?_
    obtain ⟨t, ht⟩ := (key.2 (δ / 2) (half_pos hδ)).exists
    have ht' : _ - δ / 2 ≤ i := ht
    linarith

private def parameters (u : ℝ) : Params where
  B := 5
  μ := 1
  d := 1
  q := 1
  η := 1
  γ₀ := 1
  γ₁ := 1
  γ₂ := 1
  β₀ := 1
  β₁ := 1
  β₂ := 1
  u := u

private theorem admissible (u : ℝ) (hu : 0 ≤ u) : (parameters u).Admissible := by
  constructor <;> norm_num [parameters]
  exact hu

private theorem D₀_lt (u : ℝ) : (parameters u).D₀ < (parameters u).β₀ := by
  norm_num [Params.D₀, parameters]

private theorem equilibrium (u : ℝ) :
    (parameters u).IsEquilibrium 1 (1 / 2) (1 / 2) 1 1 := by
  norm_num [Params.IsEquilibrium, Params.γ, parameters]

private theorem initial (u : ℝ) :
    (parameters u).InPhaseSet 1 (1 / 2) (1 / 2) 1 (fun _ => 1) := by
  norm_num [Params.InPhaseSet, parameters]

private theorem threshold (u : ℝ) :
    (parameters u).μ * ((parameters u).β₀ - (parameters u).D₀) /
      ((parameters u).D₀ * ((parameters u).β₀ + (parameters u).q / (parameters u).η *
        (parameters u).γ)) = 3 / 8 := by
  norm_num [Params.D₀, Params.γ, parameters]

/-- Without delay, the uniform lower bound of the infected class is at most the endemic level
`1`, and the threshold level `3 / 8` is at most `1`. -/
example : ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ (3 : ℝ) / 8 ≤ 1 := by
  obtain ⟨m, hm, h⟩ := equilibrium_level (parameters 0) (admissible 0 le_rfl)
    (by norm_num [parameters]) (by norm_num [parameters]) (D₀_lt 0)
  have := h 1 (1 / 2) (1 / 2) 1 1 (equilibrium 0) (initial 0) one_pos one_pos
  rw [threshold] at this
  exact ⟨m, hm, this⟩

/-- With delay two, the same bounds hold at the endemic equilibrium. -/
example : ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ (3 : ℝ) / 8 ≤ 1 := by
  obtain ⟨m, hm, h⟩ := equilibrium_level (parameters 2) (admissible 2 (by norm_num))
    (by norm_num [parameters]) (by norm_num [parameters]) (D₀_lt 2)
  have := h 1 (1 / 2) (1 / 2) 1 1 (equilibrium 2) (initial 2) one_pos one_pos
  rw [threshold] at this
  exact ⟨m, hm, this⟩

/-- With delay two, the infected class of the endemic solution does not tend to zero. -/
example : ¬Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 0) :=
  not_tendsto_zero (parameters 2) (admissible 2 (by norm_num)) (by norm_num [parameters])
    (by norm_num [parameters]) (D₀_lt 2)
    (S₀ := fun _ => 1) (S₁ := fun _ => 1 / 2) (S₂ := fun _ => 1 / 2) (Z := fun _ => 1)
    (((parameters 2).isSolution_const_iff 1 (1 / 2) (1 / 2) 1 1).mpr (equilibrium 2))
    (initial 2) one_pos (fun _ _ => one_pos)

/-- With delay two, the frequent lower bound at the endemic solution, with `δ = 1 / 8`. -/
example : ∃ᶠ t in atTop, (1 : ℝ) / 4 ≤ (fun _ : ℝ => (1 : ℝ)) t := by
  obtain ⟨m, -, h⟩ := permanence (parameters 2) (admissible 2 (by norm_num))
    (by norm_num [parameters]) (by norm_num [parameters]) (D₀_lt 2)
  have := (h (fun _ => 1) (fun _ => 1 / 2) (fun _ => 1 / 2) (fun _ => 1) (fun _ => 1)
    (((parameters 2).isSolution_const_iff 1 (1 / 2) (1 / 2) 1 1).mpr (equilibrium 2))
    (initial 2) one_pos (fun _ _ => one_pos)).2 (1 / 8) (by norm_num)
  rw [threshold] at this
  exact this.mono fun _ ht => le_of_eq_of_le (by norm_num) ht

end DomainsTest.Biology.Epidemiology.DelayedHIVEducationPermanence
