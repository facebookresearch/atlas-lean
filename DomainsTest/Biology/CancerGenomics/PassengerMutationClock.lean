/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.PassengerMutationClock
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum

/-! Tests for the gamma waiting time of passenger mutations along a cell lineage: a passenger count
that meets the hypotheses (non-vacuity), with the mean and spread of `S_3` there; the source's
rate and potential doubling time; and the founder of the parental clone on a single lineage, with
the numbers `N₁` and `N₂`. -/

namespace DomainsTest.Biology.CancerGenomics.PassengerMutationClock

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
open Domains.Biology.CancerGenomics.PassengerMutationClock ProbabilityTheory.PoissonProcess

/-- A passenger count meeting the hypotheses: the counting process of the coordinates of the
product of exponential laws of rate `u L` is a Poisson process of rate `u L`. -/
theorem isPoissonProcess_infinitePi {u : ℝ≥0} {L : ℕ} (hu : 0 < u) (hL : 0 < L) :
    IsPoissonProcess (count fun i (ω : ℕ → ℝ) ↦ ω i) (passengerRate u L)
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure (passengerRate u L)) := by
  have hr : 0 < passengerRate u L := mul_pos hu (Nat.cast_pos.2 hL)
  have := isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  exact isPoissonProcess_count hr
    (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩)
    (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id)

/-- With `u = 1/2` and `L = 4` (`r = 2`), `S_3` has mean `3 / 2` and standard deviation
`√3 / 2`, on a single lineage `ℕ` whose cell `m` carries passenger `m`. -/
example :
    ∫ ω, (hittingTime (count fun i (ω : ℕ → ℝ) ↦ ω i) 3 ω : ℝ)
        ∂(Measure.infinitePi fun _ : ℕ ↦ expMeasure (passengerRate (1 / 2) 4)) = 3 / 2 ∧
      √(variance (fun ω ↦ (hittingTime (count fun i (ω : ℕ → ℝ) ↦ ω i) 3 ω : ℝ))
        (Measure.infinitePi fun _ : ℕ ↦ expMeasure (passengerRate (1 / 2) 4))) = √3 / 2 := by
  have hu : (0 : ℝ≥0) < 1 / 2 := by norm_num
  obtain ⟨-, h3, -⟩ := gamma_waiting_time (C := ℕ) (M := ℕ) (origin := id) (samples := {3})
    (c := 3) hu (by norm_num : 0 < 4) (isPoissonProcess_infinitePi hu (by norm_num))
    (fun _ ↦ isChain_of_trichotomous _) (fun c ↦ finite_Iic c)
    (fun c ↦ by simp) (by simp) ⟨0, by simp [sharedPassengers]⟩
  obtain ⟨-, -, hmean, hsd, -⟩ := h3 3 (by norm_num)
  have hr : (passengerRate (1 / 2) 4 : ℝ) = 2 := by norm_num [passengerRate]
  exact ⟨by rw [hmean, hr]; norm_num, by rw [hsd, hr]; norm_num⟩

/-- The source's values `u = 5 × 10⁻¹⁰` and `L = 31.7 × 10⁶` give `r = 0.01585`. -/
example : (passengerRate 5e-10 31700000 : ℝ) = 0.01585 := by
  norm_num [passengerRate]

/-- The source's potential doubling time: `λ = 0.8`, `T_s = 10` hours and `LI = 9.5%` give about
`3.5` days. -/
example : |potentialDoublingTime 0.8 (10 / 24) 0.095 - 3.5| < 0.01 := by
  rw [abs_lt]
  constructor <;> norm_num [potentialDoublingTime]

/-- On a single lineage `0 < 1 < 2 < ⋯` in which cell `m` acquires passenger `m`, the passengers
shared by the clones founded by cells `3` and `5` are those acquired up to cell `3`: `N₁ = 4`. -/
example : sharedPassengers (id : ℕ → ℕ) {3, 5} = Iic 3 := by
  ext m
  simp only [sharedPassengers, mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq,
    id, mem_ofPred_eq, mem_Iic]
  omega

/-- There the founder of the parental clone is cell `3`. -/
example : ∃ f : ℕ, f = 3 ∧ (∀ c ∈ ({3, 5} : Set ℕ), f ≤ c) ∧
    ∀ m, m ≤ f ↔ m ∈ sharedPassengers (id : ℕ → ℕ) {3, 5} := by
  obtain ⟨f, hf, hcarry, -⟩ := exists_founder (fun _ ↦ isChain_of_trichotomous _)
    (fun c ↦ finite_Iic c) (origin := (id : ℕ → ℕ)) (samples := {3, 5}) ⟨3, by simp⟩
    ⟨0, by simp [sharedPassengers]⟩
  have h3 : f = 3 :=
    le_antisymm (hf 3 (by simp)) ((hcarry 3).2 (by simp [sharedPassengers]))
  exact ⟨f, h3, hf, hcarry⟩

/-- The clone founded by cell `5` carries `N₂ = 2` passengers (`4` and `5`) that the founder `3`
of the parental clone lacks. -/
example : {m : ℕ | id m ≤ 5 ∧ ¬id m ≤ 3}.ncard = 2 := by
  rw [show {m : ℕ | id m ≤ 5 ∧ ¬id m ≤ 3} = ({4, 5} : Finset ℕ) by
    ext m; simp only [id, mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff]; omega]
  rw [ncard_coe_finset]
  rfl

end DomainsTest.Biology.CancerGenomics.PassengerMutationClock
