/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AtomMixtureTestingRegion

open InformationTheory MeasureTheory Set

-- At type-I error 1/4, the smallest attainable alternative acceptance is 1/4.
example : IsLeast {b : ℝ | ∃ f : ℝ → ℝ, (Measurable f ∧ ∀ x, f x ∈ Icc (0:ℝ) 1) ∧
    3/4 ≤ (∫ x in (0:ℝ)..1, f x) ∧ (∫ x in (0:ℝ)..(1/2), f x) + f 1/2 = b} (1/4) := by
  have h := atom_mixture_testing_region.2 (3/4) ⟨by norm_num, by norm_num⟩
  change IsLeast _ (max 0 ((3:ℝ)/4-1/2)) at h
  rw [show max (0:ℝ) (3/4-1/2) = 1/4 by norm_num] at h
  exact h
