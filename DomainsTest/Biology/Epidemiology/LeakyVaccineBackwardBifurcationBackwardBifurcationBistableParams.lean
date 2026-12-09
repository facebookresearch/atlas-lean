/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcationBackwardBifurcationBistableParams

/-!
# Tests for backward bifurcation in the `bistableParams` family

Uses
`Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcationBackwardBifurcationBistableParams.backwardBifurcation_bistableParams`
on the non-degenerate instance `ε = 1/2`, giving a rate with `1/2 < R₀ < 1` and a positive
equilibrium within `1/2` of the disease-free state.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Theorem 3.7, and Appendix C.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.LeakyVaccineBackwardBifurcationBackwardBifurcationBistableParams

open Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcation

theorem exists_rate_half :
    ∃ β : ℝ, 1 / 2 < reproductionNumber { bistableParams with β := β } ∧
      reproductionNumber { bistableParams with β := β } < 1 ∧
      ∃ x : Fin 4 ⊕ Fin 4 → ℝ, (∀ i, 0 < x i) ∧ field { bistableParams with β := β } x = 0 ∧
        ‖x - dfe bistableParams‖ < 1 / 2 := by
  obtain ⟨β, h1, h2, x, hpos, hfield, hdist⟩ :=
    Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcationBackwardBifurcationBistableParams.backwardBifurcation_bistableParams
      (ε := 1 / 2) (by norm_num)
  have h11 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h11] at h1
  exact ⟨β, h1, h2, x, hpos, hfield, hdist⟩

end DomainsTest.Biology.Epidemiology.LeakyVaccineBackwardBifurcationBackwardBifurcationBistableParams
