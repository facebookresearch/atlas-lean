/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.InformationDrivenVaccinationFinalSize
import DomainsTest.Biology.Epidemiology.InformationVaccinationFinalSize

/-!
# Tests for information-driven vaccination final-size relations

The existing explicit solution has nonzero incidence, distinct nonzero recovery and death
kernels, and nonconstant propensity. Applying the new theorem to it tests both integral
identities, vaccination and its exponential bound, the auxiliary function's monotonicity and
endpoint limits, and the unique root at level six.

Sources: S. Ghosh, M. Banerjee and V. Volpert, "An Age-Distributed Immuno-Epidemiological Model
with Information-Based Vaccination Decision", Mathematics 14 (2025), 162, Section 2.2,
condition (10), Section 3, equations (11)–(15) with `ε = 1`, and Section 3.2, equations (20)–(23),
https://doi.org/10.3390/math14010162. The same authors, "An age-distributed immuno-epidemiological
model with information-based vaccination decision", arXiv:2404.00365v1 (2024), Section 2,
condition (2.10), and Section 4, equations (4.1)–(4.5) and estimates (4.6)–(4.13),
https://doi.org/10.48550/arXiv.2404.00365.
-/

public section

namespace DomainsTest.Biology.Epidemiology.InformationDrivenVaccinationFinalSize

open Domains.Biology.Epidemiology.InformationVaccinationFinalSize
open DomainsTest.Biology.Epidemiology.InformationVaccinationFinalSize
open WantedExt.Biology.InformationDrivenVaccinationFinalSizeWanted
open Filter MeasureTheory
open scoped Topology

private theorem explicit_relations :
    (∀ t : ℝ, 0 ≤ t →
      1 - vacc t = Real.exp (-(∫ ζ in 0..t, prop (id (infd ζ))))) ∧
    (2 = ∫ t in Set.Ioi 0, incidence (1 / 3) susc vacc infd t) ∧
    (Real.log 3 = (1 / 3) * ∫ t in Set.Ioi 0, (1 - vacc t) * infd t) ∧
    (∀ t : ℝ, 0 ≤ t → 1 - vacc t ≤ Real.exp (-(1 / 6) * t)) ∧
    StrictAntiOn finalSizeFunction (Set.Ioo 0 1) ∧
    Tendsto finalSizeFunction (𝓝[>] 0) atTop ∧
    Tendsto finalSizeFunction (𝓝[<] 1) (𝓝 1) ∧
    (∃! x : ℝ, x ∈ Set.Ioo 0 1 ∧ finalSizeFunction x = 6) := by
  have hSpos : ∀ t : ℝ, 0 ≤ t → 0 < susc t := by
    intro t _
    unfold susc
    have := u_pos t
    linarith
  have hIpos : 0 < infd 0 := by rw [initial_values.2.1]; norm_num
  have hρ0 : vacc 0 ≤ 1 := by rw [initial_values.2.2]; norm_num
  have hJ := (isSolution_explicit.integral_incidence_eq continuous_prop continuous_id
    (by norm_num) (hSpos 0 le_rfl).le hIpos hρ0 tendsto_susc).1
  have hexposure := (isSolution_explicit.log_div_eq_integral continuous_prop continuous_id
    (by norm_num) (hSpos 0 le_rfl) hIpos hρ0 tendsto_susc (by norm_num)).1
  have hPcont : ContinuousOn (fun t => prop (id (infd t))) (Set.Ici 0) :=
    (continuous_prop.comp continuous_id).comp_continuousOn
      (fun t ht => (hasDerivAt_infd ht).continuousAt.continuousWithinAt)
  have hr : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable rker volume 0 T := by
    intro T hT
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    exact isSolution_explicit.integrableOn_recovery.mono_set Set.Icc_subset_Ici_self
  have hd : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable dker volume 0 T := by
    intro T hT
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    exact isSolution_explicit.integrableOn_death.mono_set Set.Icc_subset_Ici_self
  obtain ⟨hv, hj, hl, hb, hanti, hzero, hone, hroot⟩ :=
    final_size_information_driven_vaccination (1 / 3) 3 0 1
      susc infd recd dead vacc rker dker id prop (by norm_num)
      initial_values.1 initial_values.2.2 hSpos
      (fun t ht => (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_infd ht))
      (by norm_num) (by norm_num) (by norm_num) tendsto_susc
      isSolution_explicit.recovery_nonneg isSolution_explicit.death_nonneg hr hd
      (fun ζ t₀ _ hζ => cohort_rker_dker ζ t₀ hζ)
      (fun t ht => (by norm_num : (0 : ℝ) ≤ 1 / 6).trans (prop_infd_ge ht))
      (fun T hT => (hPcont.mono (by
        rw [Set.uIcc_of_le hT]
        exact Set.Icc_subset_Ici_self)).intervalIntegrable)
      hJ hexposure (fun t ht => hasDerivAt_susc ht) (fun t ht => hasDerivAt_infd ht)
      (fun t ht => hasDerivAt_recd ht) (fun t ht => hasDerivAt_dead ht)
      (fun t ht => hasDerivAt_vacc ht)
  refine ⟨?_, ?_, ?_, ?_, hanti, hzero, hone, ?_⟩
  · simpa only [sub_zero, one_mul] using hv
  · convert hj using 1
    norm_num
  · simpa only [div_one] using hl
  · simpa only [sub_zero, one_mul] using
      hb (1 / 6) (by norm_num) (fun t ht => prop_infd_ge ht)
  · convert hroot (1 / 6) (by norm_num) (by norm_num [finalSizeLevel]) using 1
    norm_num [finalSizeLevel]

private theorem incidence_integral : 2 = ∫ t in Set.Ioi 0, incidence (1 / 3) susc vacc infd t :=
  explicit_relations.2.1

private theorem log_identity : Real.log 3 = (1 / 3) * ∫ t in Set.Ioi 0, (1 - vacc t) * infd t :=
  explicit_relations.2.2.1

private theorem vaccination_formula (t : ℝ) (ht : 0 ≤ t) :
    1 - vacc t = Real.exp (-(∫ ζ in 0..t, prop (id (infd ζ)))) :=
  explicit_relations.1 t ht

private theorem vaccination_bound (t : ℝ) (ht : 0 ≤ t) : 1 - vacc t ≤ Real.exp (-(1 / 6) * t) :=
  explicit_relations.2.2.2.1 t ht

private theorem auxiliary_decreases : finalSizeFunction (1 / 2) < finalSizeFunction (1 / 4) :=
  explicit_relations.2.2.2.2.1 (by norm_num) (by norm_num) (by norm_num)

private theorem auxiliary_limit_zero : Tendsto finalSizeFunction (𝓝[>] 0) atTop :=
  explicit_relations.2.2.2.2.2.1

private theorem auxiliary_limit_one : Tendsto finalSizeFunction (𝓝[<] 1) (𝓝 1) :=
  explicit_relations.2.2.2.2.2.2.1

private theorem unique_level_six_root : ∃! x : ℝ, x ∈ Set.Ioo 0 1 ∧ finalSizeFunction x = 6 :=
  explicit_relations.2.2.2.2.2.2.2

private theorem initial_incidence : incidence (1 / 3) susc vacc infd 0 = 1 := by
  simpa only [u_zero] using incidence_eq (t := 0) le_rfl

end DomainsTest.Biology.Epidemiology.InformationDrivenVaccinationFinalSize
