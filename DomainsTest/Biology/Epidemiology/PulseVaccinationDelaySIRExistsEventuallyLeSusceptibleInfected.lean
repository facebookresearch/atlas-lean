/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PulseVaccinationDelaySIRExistsEventuallyLeSusceptibleInfected

/-!
# Tests for permanence with pulse vaccination and distributed delay

With birth and death rate `8`, reproduction number `7`, a uniform delay kernel, and one third
of the susceptibles vaccinated at each pulse, the persistence number is `7/4`. The tests
check both eventual lower bounds for these parameters and rule out convergence to zero of
the infected fraction.
-/

open Filter Real Set
open scoped Topology
open Domains.Biology.Epidemiology.PulseVaccinationDelaySIR
open WantedExt.Biology.Epidemiology.PulseVaccinationDelaySIRWanted

namespace DomainsTest.Biology.Epidemiology.PulseVaccinationDelaySIR

private noncomputable def permanenceParams : Params where
  μ := 8
  R₀ := 7
  h := log 2 / 8
  f := fun _ => 8 / log 2
  θ := 1 / 3
  τ := log 2 / 8

private theorem log_two_pos : 0 < log 2 := log_pos (by norm_num)

private theorem permanenceParams_admissible : permanenceParams.Admissible where
  μ_pos := by norm_num [permanenceParams]
  R₀_pos := by norm_num [permanenceParams]
  h_pos := div_pos log_two_pos (by norm_num)
  θ_pos := by norm_num [permanenceParams]
  θ_lt_one := by norm_num [permanenceParams]
  τ_pos := div_pos log_two_pos (by norm_num)
  kernel := by
    refine ⟨fun _ _ => div_nonneg (by norm_num) log_two_pos.le, intervalIntegrable_const, ?_⟩
    simp only [permanenceParams, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp [log_two_pos.ne']

private theorem permanenceParams_persistenceNumber :
    permanenceParams.persistenceNumber = 7 / 4 := by
  have he : exp (-8 * (log 2 / 8)) = 1 / 2 := by
    rw [show -8 * (log 2 / 8) = -(log 2) by ring, exp_neg, exp_log (by norm_num)]
    norm_num
  simp only [Params.persistenceNumber, Params.eradicationNumber, permanenceParams, he]
  norm_num

private theorem permanenceParams_eventually_mem_box :
    ∃ c > 0, ∀ S I : ℝ → ℝ, permanenceParams.IsSolution S I →
      (∀ t, -permanenceParams.h ≤ t → S t ∈ Icc 0 1) →
      (∀ t, -permanenceParams.h ≤ t → I t ∈ Icc 0 1) →
      0 < I 0 → ∀ᶠ t in atTop, (S t, I t) ∈ Icc c 1 ×ˢ Icc c 1 := by
  obtain ⟨c, hc, hbound⟩ := exists_eventually_le_susceptible_infected permanenceParams
    permanenceParams_admissible (by rw [permanenceParams_persistenceNumber]; norm_num)
    (by norm_num [permanenceParams])
  refine ⟨c, hc, fun S I hsol hS hI hI₀ => ?_⟩
  filter_upwards [hbound S I hsol hS hI hI₀, eventually_ge_atTop (-permanenceParams.h)] with
    t hlow ht
  exact ⟨⟨hlow.1, (hS t ht).2⟩, ⟨hlow.2, (hI t ht).2⟩⟩

example {S I : ℝ → ℝ} (hsol : permanenceParams.IsSolution S I)
    (hS : ∀ t, -permanenceParams.h ≤ t → S t ∈ Icc 0 1)
    (hI : ∀ t, -permanenceParams.h ≤ t → I t ∈ Icc 0 1) (hI₀ : 0 < I 0) :
    ¬ Tendsto I atTop (𝓝 0) := by
  intro hzero
  obtain ⟨c, hc, hbound⟩ := permanenceParams_eventually_mem_box
  have hlt := hzero.eventually (gt_mem_nhds hc)
  have hle := (hbound S I hsol hS hI hI₀).mono fun _ ht => ht.2.1
  obtain ⟨t, ht, ht'⟩ := (hlt.and hle).exists
  exact (not_lt_of_ge (show c ≤ I t from ht')) ht

end DomainsTest.Biology.Epidemiology.PulseVaccinationDelaySIR
