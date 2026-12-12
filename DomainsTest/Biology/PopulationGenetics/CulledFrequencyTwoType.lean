/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.CulledFrequencyTwoType

/-! Tests for the culled frequency process: a neutral model with constant interaction terms,
the values of the diffusion coefficient, the frequency jump, and the vanishing of the
coefficient `θ_k` beyond the largest degree. -/

open Set

namespace DomainsTest.Biology.PopulationGenetics.CulledFrequencyTwoType

open Domains.Biology.PopulationGenetics.CulledFrequencyTwoType

/-- A neutral model: no immigration, no interaction, unit Gaussian branching coefficients and
no jumps. -/
noncomputable def neutralModel : Model where
  η₁ := 0
  η₂ := 0
  b := fun _ _ _ => 0
  c₁ := 1
  c₂ := 1
  μ₁ := 0
  μ₂ := 0
  ν := 0

/-- Its diffusion coefficient at total mass `z` is the Wright–Fisher one, `2r(1-r)/z`. -/
theorem diffusionCoeff_neutral (z r : ℝ) :
    neutralModel.diffusionCoeff z r = 2 * r * (1 - r) / z := by
  rw [Model.diffusionCoeff]
  simp only [neutralModel]
  ring_nf

/-- At `r = 1/2` and `z = 1` it is `1/2`. -/
theorem diffusionCoeff_neutral_half : neutralModel.diffusionCoeff 1 (1 / 2) = 1 / 2 := by
  rw [diffusionCoeff_neutral]
  norm_num

/-- The diffusion coefficient vanishes at both ends of the unit interval. -/
theorem diffusionCoeff_ends (z : ℝ) :
    neutralModel.diffusionCoeff z 0 = 0 ∧ neutralModel.diffusionCoeff z 1 = 0 :=
  diffusionCoeff_eq_zero neutralModel z

/-- A reproduction event producing only type-`1` mass raises the frequency,
`r ↦ r + (1 - r)u₁`. -/
theorem freqJump_type_one (r u : ℝ) : Model.freqJump r (u, 0) = r + (1 - r) * u := by
  simp [Model.freqJump]

/-- A reproduction event producing only type-`2` mass lowers it. -/
theorem freqJump_type_two (r u : ℝ) : Model.freqJump r (0, u) = r - r * u := by
  simp [Model.freqJump]

/-- With constant interaction terms (all degrees `0`), `θ_k` vanishes for `k ≥ 1`. -/
theorem theta_eq_zero_const (a : Fin 2 → Fin 2 → ℕ → ℝ) (z : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    theta a (fun _ _ => 0) z k = 0 :=
  theta_eq_zero_of_lt a (fun _ _ => 0) z (by omega) (by omega) (by omega) (by omega)

end DomainsTest.Biology.PopulationGenetics.CulledFrequencyTwoType
