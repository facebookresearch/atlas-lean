/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Queueing.MMsBalance
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-! # Geometric balance distribution of the M/M/1 queue -/

namespace ProbabilityTheory

/-- **Balance distribution of the M/M/1 queue.** For arrival rate `λ ≥ 0` and service rate
`μ > 0`, a nonnegative normalized sequence solves `λ π n = μ π (n + 1)` at every `n` exactly
when `λ < μ` and its masses are `(1 - ρ) * ρ ^ n`, with `ρ = λ / μ`. In particular the stable
case has exactly one solution, and zero arrivals put all mass at zero. The statement is about
balance equations, not path construction, stationarity or the mean queue length.

Source: J. Figueroa-O'Farrill, *Mathematics for Informatics 4a*, University of Edinburgh,
Lecture 21, 4 April 2012, slides 9–11, specialized to one server. -/
public theorem isMM1BalanceDistribution_iff {arrival service : ℝ}
    (harrival : 0 ≤ arrival) (hservice : 0 < service) (π : ℕ → ℝ) :
    IsMMsBalanceDistribution 1 arrival service π ↔
      arrival < service ∧ π = fun n ↦ (1 - arrival / service) * (arrival / service) ^ n := by
  let ρ := arrival / service
  have hρ_nonneg : 0 ≤ ρ := div_nonneg harrival hservice.le
  have hgeneral := mms_balance_distribution 1 le_rfl harrival hservice
  have hstable : (∃ q, IsMMsBalanceDistribution 1 arrival service q) ↔ arrival < service := by
    simpa only [Nat.cast_one, one_mul] using hgeneral.1
  have hgeometric (h : arrival < service) :
      IsMMsBalanceDistribution 1 arrival service (fun n ↦ (1 - ρ) * ρ ^ n) := by
    have hρ_lt : ρ < 1 := (div_lt_one hservice).mpr h
    have hnorm : (1 - ρ) * (1 - ρ)⁻¹ = 1 :=
      mul_inv_cancel₀ (sub_ne_zero.mpr (ne_of_gt hρ_lt))
    refine ⟨fun n ↦ mul_nonneg (sub_nonneg.mpr hρ_lt.le) (pow_nonneg hρ_nonneg n), ?_, ?_⟩
    · simpa only [hnorm] using (hasSum_geometric_of_lt_one hρ_nonneg hρ_lt).mul_left (1 - ρ)
    · intro n
      have hrate : service * ρ = arrival := by
        dsimp [ρ]
        rw [mul_comm, div_mul_cancel₀ _ hservice.ne']
      rw [mmsDeathRate, min_eq_right (Nat.succ_pos n), Nat.cast_one, one_mul, pow_succ]
      calc
        arrival * ((1 - ρ) * ρ ^ n) = (service * ρ) * ((1 - ρ) * ρ ^ n) := by rw [hrate]
        _ = service * ((1 - ρ) * (ρ ^ n * ρ)) := by ring
  constructor
  · intro hπ
    have h := hstable.mp ⟨π, hπ⟩
    exact ⟨h, ((hgeneral.2 π hπ).1 _ (hgeometric h)).symm⟩
  · rintro ⟨h, rfl⟩
    exact hgeometric h

end ProbabilityTheory
