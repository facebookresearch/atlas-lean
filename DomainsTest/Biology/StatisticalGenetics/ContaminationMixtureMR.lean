/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.ContaminationMixtureMR

/-! # Boundary checks for contamination mixture estimation -/

@[expose] public section

open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization
open ProbabilityTheory Real

private noncomputable def singletonFit : ContaminationMixture Unit :=
  ⟨fun _ => 0, fun _ => 1, fun _ => by norm_num, 1, by norm_num⟩

-- At the observed ratio the valid component wins. At a distant candidate it does not:
-- its standardized squared deviation is four, whereas the threshold is log 2.
example : singletonFit.selected 0 () = true ∧ singletonFit.selected 2 () = false := by
  constructor
  · rw [ContaminationMixture.selected_eq_true_iff]
    simpa [singletonFit] using log_pos (by norm_num : (1 : ℝ) < 2)
  · apply Bool.eq_false_iff.mpr
    rw [ContaminationMixture.selected_eq_true_iff]
    norm_num [singletonFit]
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

-- The singleton ratio is a global maximizer, not just optimal among all-valid assignments.
example : (0 : ℝ) ∈ singletonFit.estimates := by
  intro t
  apply singletonFit.profileLikelihood_mono_of_residuals
  intro j
  simp [singletonFit, sq_nonneg]

-- Ratios 1 and 3 with standard errors 1 and 2 have all-valid IVW mean 7/5, not 2.
private noncomputable def pairFit : ContaminationMixture Bool :=
  ⟨fun j => if j then 3 else 1, fun j => if j then 2 else 1,
    fun j => by cases j <;> norm_num, 1, by norm_num⟩

example : pairFit.assignedIVW (fun _ => true) = 7 / 5 := by
  norm_num [ContaminationMixture.assignedIVW, ivw, ivwWeight, pairFit, Fintype.sum_bool]

-- With no variants the empty product is one at every candidate, hence every real is a fit.
example (D : ContaminationMixture (Fin 0)) : D.estimates = Set.univ := by
  ext θ
  simp [ContaminationMixture.estimates, ContaminationMixture.profileLikelihood]

-- A one-variant fit has no residual degree of freedom for estimating overdispersion.
example (m : ℝ) : singletonFit.adjustedConfidenceSet m = none := by
  unfold ContaminationMixture.adjustedConfidenceSet
  split
  · rename_i h
    have hc := Finset.card_filter_le (s := (Finset.univ : Finset Unit))
      (fun j => singletonFit.selected m j = true)
    simp at hc
    omega
  · rfl

-- An inflation factor less than one does not narrow the reference set.
example {ι : Type*} [Fintype ι] (D : ContaminationMixture ι) (m : ℝ) :
    D.confidenceSet m 0 = D.confidenceSet m 1 := by
  simp [ContaminationMixture.confidenceSet]
