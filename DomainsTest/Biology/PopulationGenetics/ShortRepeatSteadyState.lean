/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.ShortRepeatSteadyState
import Mathlib.Tactic

/-!
# Tests for the geometric steady state of short repeat lengths

`IsTract` on explicit configurations, and the main results at equal substitution rates
`μ = ν = 1`, where `p_A = p_B = 1/2`.
-/

@[expose] public noncomputable section

open Finset Matrix ProbabilityTheory Domains.Biology.PopulationGenetics.ShortRepeatSteadyState

namespace DomainsTest.Biology.PopulationGenetics.ShortRepeatSteadyState

/-- The configuration `B A A B` has a tract of two motif units after unit `0`. -/
example : IsTract 0 2 (![0, 1, 1, 0] : Fin 4 → Fin 2) := by decide

/-- The configuration `B A B B` has no tract of two motif units after unit `0`. -/
example : ¬ IsTract 0 2 (![0, 1, 0, 0] : Fin 4 → Fin 2) := by decide

/-- The configuration `A B A B`, whose unit `0` lies outside the window of units `1` to `3`, has a
tract of one motif unit after unit `1`. -/
example : IsTract 1 1 (![1, 0, 1, 0] : Fin 4 → Fin 2) := by decide

/-- At `μ = ν = 1`, `unitLaw 1 1 = (1/2, 1/2)` is the only probability vector `ρ` on `Fin 2`
with `ρ ᵥ* unitRate 1 1 = 0`. -/
example (ρ : Fin 2 → ℝ) (hρ0 : ∀ a, 0 ≤ ρ a) (hρ1 : ∑ a, ρ a = 1)
    (hρ : ρ ᵥ* unitRate 1 1 = 0) : ρ = ![1 / 2, 1 / 2] := by
  rw [((unitLaw_isStationary zero_le_one one_pos).2.2.2 ρ).mp ⟨hρ0, hρ1, hρ⟩]
  funext a
  fin_cases a <;> norm_num [unitLaw]

/-- At `μ = ν = 1`, for a sequence of `4` units, every probability vector `ρ` with
`ρ ᵥ* seqRate 1 1 4 = 0` gives a tract of two motif units after unit `0` total weight `1/16`. -/
example (ρ : (Fin 4 → Fin 2) → ℝ) (hρ0 : ∀ σ, 0 ≤ ρ σ) (hρ1 : ∑ σ, ρ σ = 1)
    (hρ : ρ ᵥ* seqRate 1 1 4 = 0) :
    ∑ σ ∈ univ.filter (IsTract 0 2 (n := 4)), ρ σ = 1 / 16 := by
  rw [sum_isTract_of_stationary one_pos one_pos (by norm_num) hρ0 hρ1 hρ]
  norm_num

/-- At `μ = ν = 1`, for a sequence of `5` units, the `seqLaw`-weight of a tract of three motif
units after unit `0` is `1/4` times that of a tract of one motif unit after unit `2`. -/
example :
    ∑ σ ∈ univ.filter (IsTract 0 3 (n := 5)), seqLaw 1 1 5 σ =
      1 / 4 * ∑ σ ∈ univ.filter (IsTract 2 1 (n := 5)), seqLaw 1 1 5 σ := by
  rw [(sum_seqLaw_isTract (by norm_num) (by norm_num : 0 + 3 + 1 < 5)).2 (i' := 2)
    (by norm_num) (by norm_num)]
  norm_num

end DomainsTest.Biology.PopulationGenetics.ShortRepeatSteadyState
