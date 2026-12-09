/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.NonadaptiveSQGTLowerBound
import Mathlib.Probability.Distributions.Uniform

/-!
# Tests of the nonadaptive semi-quantitative group testing bound

Apply `WantedExt.Biology.NonadaptiveSQGTLowerBoundWanted.nonadaptive_test_lower_bound`
to binary tests, saturation level two, and an independent uniform two-point seed.
Each population exceeds the number recoverable under the asserted bound, so these applications
derive positive lower bounds on reconstruction error for every pool family and decoder.
-/

open MeasureTheory ProbabilityTheory
open scoped unitInterval
open WantedExt.Biology.NonadaptiveSQGTLowerBoundWanted

namespace DomainsTest.Biology.NonadaptiveSQGTLowerBound

private noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

example : ∃ ε : ℝ, 0 < ε ∧
    ∀ (pools : Fin 1 → Fin 1 → Finset (Fin 3))
      (decode : Fin 1 → (Fin 1 → Fin 2) → (Fin 3 → Bool)),
      ε ≤ errorProbability 1 half (Measure.dirac 0) pools decode := by
  obtain ⟨ε, hε, hbound⟩ := nonadaptive_test_lower_bound 1 (by decide) half
    (by norm_num [half]) (by norm_num [half])
  refine ⟨ε, hε, ?_⟩
  intro pools decode
  by_contra h
  have h := hbound 3 1 1 (Measure.dirac 0) (by infer_instance) pools decode (not_le.mp h)
  norm_num at h

example : ∃ ε : ℝ, 0 < ε ∧
    ∀ (pools : Fin 1 → Fin 2 → Finset (Fin 5))
      (decode : Fin 1 → (Fin 2 → Fin 3) → (Fin 5 → Bool)),
      ε ≤ errorProbability 2 half (Measure.dirac 0) pools decode := by
  obtain ⟨ε, hε, hbound⟩ := nonadaptive_test_lower_bound 2 (by decide) half
    (by norm_num [half]) (by norm_num [half])
  refine ⟨ε, hε, ?_⟩
  intro pools decode
  by_contra h
  have h := hbound 5 2 1 (Measure.dirac 0) (by infer_instance) pools decode (not_le.mp h)
  norm_num at h

example : ∃ ε : ℝ, 0 < ε ∧
    ∀ (pools : Fin 2 → Fin 1 → Finset (Fin 3))
      (decode : Fin 2 → (Fin 1 → Fin 2) → (Fin 3 → Bool)),
      ε ≤ errorProbability 1 half
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))) pools decode := by
  obtain ⟨ε, hε, hbound⟩ := nonadaptive_test_lower_bound 1 (by decide) half
    (by norm_num [half]) (by norm_num [half])
  refine ⟨ε, hε, ?_⟩
  intro pools decode
  by_contra h
  have hμ : IsProbabilityMeasure
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))) := by
    constructor
    norm_num [Measure.uniformOfFinset_apply]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  have h := hbound 3 1 2 (Measure.uniformOfFinset (Finset.univ : Finset (Fin 2)))
    hμ pools decode (not_le.mp h)
  norm_num at h

end DomainsTest.Biology.NonadaptiveSQGTLowerBound
