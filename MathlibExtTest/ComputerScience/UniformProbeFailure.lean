/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.UniformProbeFailure
import Mathlib.Tactic.NormNum

/-!
# Tests for failure probability and conditional mean of uniform probes

Two independent probes into two slots test a half-free subarray and an all-free
subarray. The half-free case derives success probability `3 / 4`; the all-free
case has failure probability zero and conditional mean one. Concrete probe
sequences also test first-success indices one and two and total failure.

Source: Martín Farach-Colton, Andrew Krapivin, and William Kuszmaul,
*Optimal Bounds for Open Addressing Without Reordering*, FOCS 2024, arXiv:2501.02305.
-/

open MeasureTheory ProbabilityTheory

namespace MathlibExtTest.ComputerScience.UniformProbeFailure

private instance slot_probability : IsProbabilityMeasure
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))) where
  measure_univ := by
    rw [Measure.uniformOfFinset_apply]
    norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num)

private noncomputable def probesMeasure : Measure (Fin 2 → Fin 2) :=
  Measure.pi fun _ : Fin 2 ↦ Measure.uniformOfFinset Finset.univ

private instance : IsProbabilityMeasure probesMeasure := by
  unfold probesMeasure
  infer_instance

example :
    let failure : Set (Fin 2 → Fin 2) := {ω | ∀ i, ω i ∉ ({0} : Finset (Fin 2))}
    let success := failureᶜ
    (probesMeasure failure).toReal = 1 / 4 ∧
      (probesMeasure success).toReal = 3 / 4 ∧
      0 < probesMeasure success ∧
      (∫ ω, (firstFreeProbeIndex {0} ω : ℝ) ∂cond probesMeasure success) ≤ 2 := by
  have h := uniformProbes_failure_and_conditional_mean probesMeasure 2 2
    (by decide) (by decide) {0} (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (fun i ω ↦ ω i) (fun i ↦ measurable_pi_apply i)
    (fun i ↦ (measurePreserving_eval
      (fun _ : Fin 2 ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))) i).map_eq)
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
  dsimp only at h ⊢
  have hfailure :
      (probesMeasure {ω | ∀ i, ω i ∉ ({0} : Finset (Fin 2))}).toReal = 1 / 4 := by
    convert h.1 using 1; norm_num
  have hsuccess : probesMeasure.real {ω | ∀ i, ω i ∉ ({0} : Finset (Fin 2))}ᶜ = 3 / 4 := by
    rw [probReal_compl_eq_one_sub]
    · change 1 - (probesMeasure _).toReal = _
      rw [hfailure]
      norm_num
    · exact (Set.toFinite _).measurableSet
  refine ⟨hfailure, hsuccess, h.2.2.1, ?_⟩
  simpa using h.2.2.2

example :
    let failure : Set (Fin 2 → Fin 2) := {ω | ∀ i, ω i ∉ (Finset.univ : Finset (Fin 2))}
    let success := failureᶜ
    (probesMeasure failure).toReal = 0 ∧
      0 < probesMeasure success ∧
      (∫ ω, (firstFreeProbeIndex Finset.univ ω : ℝ) ∂cond probesMeasure success) = 1 := by
  have h := uniformProbes_failure_and_conditional_mean probesMeasure 2 2
    (by decide) (by decide) Finset.univ 1 (by norm_num) (by norm_num) (by norm_num)
    (fun i ω ↦ ω i) (fun i ↦ measurable_pi_apply i)
    (fun i ↦ (measurePreserving_eval
      (fun _ : Fin 2 ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))) i).map_eq)
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
  dsimp only at h ⊢
  refine ⟨by convert h.1 using 1; norm_num, h.2.2.1, ?_⟩
  have hindex (ω : Fin 2 → Fin 2) : firstFreeProbeIndex Finset.univ ω = 1 := by
    simp only [firstFreeProbeIndex, Finset.mem_univ, Finset.filter_true]
    simp [Finset.univ_fin2]
  simp_rw [hindex]
  simp [ProbabilityTheory.cond]

example : firstFreeProbeIndex ({0} : Finset (Fin 2)) (fun _ : Fin 2 ↦ 0) = 1 := by
  decide

example : firstFreeProbeIndex ({0} : Finset (Fin 2)) (fun i : Fin 2 ↦ 1 - i) = 2 := by
  decide

example : firstFreeProbeIndex ({0} : Finset (Fin 2)) (fun _ : Fin 2 ↦ 1) = 0 := by
  decide

end MathlibExtTest.ComputerScience.UniformProbeFailure
