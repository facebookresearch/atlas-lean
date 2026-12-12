/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PassengerMutationFixation

/-! # Tests for fixation of neutral passengers during clonal expansion -/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

open MeasureTheory ProbabilityTheory Set
open Domains.Biology.CancerGenomics.PassengerMutationFraction
open Domains.Biology.CancerGenomics.SurvivingPassengerFixation
open Domains.Biology.CancerGenomics.PassengerMutationFixation

-- At the same positive rate, zero and three surviving competitors give opposite fixation events.
example : (∀ᵐ x ∂conditionalFractionLaw 0.28 0, x = 1) ∧
    ∀ᵐ x ∂conditionalFractionLaw 0.28 3, x ≠ 1 := by
  constructor
  · simpa using ae_fixation_iff_no_surviving_competitors (r := 0.28) (by norm_num) 0
  · simpa using ae_fixation_iff_no_surviving_competitors (r := 0.28) (by norm_num) 3

-- For the second surviving passenger the two exome examples are below 0.2% and above 35%.
example : (kthFractionLaw 2 0.015 0.72).real {1} < 0.002 ∧
    0.35 < (kthFractionLaw 2 0.015 0.99).real {1} := by
  obtain ⟨h, h'⟩ := exome_fixation_bounds (k := 2) (by norm_num)
  exact ⟨h.2.trans (by norm_num), lt_trans (by norm_num : (0.35 : ℝ) < 0.598 ^ 2) h'.1⟩

-- The turnover comparison also applies away from the exome example.
example : (kthFractionLaw 3 0.1 0.4).real {1} < (kthFractionLaw 3 0.1 0.8).real {1} :=
  fixation_strictMonoOn_turnover (by norm_num) (by norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)

-- At a fixation probability of exactly one half, the median is still one.
example : (kthFractionLaw 1 0.5 (Real.exp (-0.5))).real {1} = 1 / 2 ∧
    IsMedian (kthFractionLaw 1 0.5 (Real.exp (-0.5))) 1 := by
  have hδ : Real.exp (-0.5) ∈ Ioo 0 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  constructor
  · rw [kthFractionLaw_real_singleton_one_eq le_rfl (by norm_num) ⟨hδ.1, hδ.2.le⟩, Real.log_exp]
    norm_num
  · rw [isMedian_kthFractionLaw_iff le_rfl (by norm_num) hδ, Nat.cast_one, div_one, Real.rpow_one]
    rw [show (0.5 : ℝ) * (1 - 2) = -0.5 by norm_num, div_self (sub_pos.mpr hδ.2).ne', min_self]

end
