/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Labor.TelephoneLineMatchingRate
public import DomainsTest.Economics.Labor.TelephoneLineMatching
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the telephone-line matching rate

For the processes of the telephone-line matching tests, the steady state is `1/2` with matching
rate `1/4` (`u = v = α = γ = 1`, `p = 1/2`) and `3/5` with matching rate `6/5` (`u = 2`, `v = 1`,
`α = 1`, `γ = 3`, `p = 1`), each the only one. The contact function is concave between two points,
homogeneous, and the contact rate of the second process tends to its application rate `2` as the
vacancies grow.
-/

@[expose] public noncomputable section

open Set Filter Topology Domains.Economics.Labor.TelephoneLineMatching

namespace DomainsTest.Economics.Labor.TelephoneLineMatchingRate

open DomainsTest.Economics.Labor.TelephoneLineMatching

-- For `u = v = α = γ = 1` and `p = 1/2`, the only steady state is `1/2`, with matching rate `1/4`.
example : ∀ v₀, unitProcess.IsSteadyState v₀ →
    v₀ = 1 / 2 ∧ unitProcess.matchingRate v₀ = 1 / 4 := by
  intro v₀ hv₀
  obtain ⟨h1, h2⟩ := (Process.matchingRate_steadyState unitProcess).2 v₀ hv₀
  norm_num [unitProcess] at h1 h2
  exact ⟨h1, h2⟩

-- For `u = 2`, `v = 1`, `α = 1`, `γ = 3` and `p = 1`, the only steady state is `3/5`, with
-- matching rate `6/5`.
example : ∀ v₀, sampleProcess.IsSteadyState v₀ →
    v₀ = 3 / 5 ∧ sampleProcess.matchingRate v₀ = 6 / 5 := by
  intro v₀ hv₀
  obtain ⟨h1, h2⟩ := (Process.matchingRate_steadyState sampleProcess).2 v₀ hv₀
  norm_num [sampleProcess] at h1 h2
  exact ⟨h1, h2⟩

-- A steady state exists, and it is unique.
example : ∃! v₀, sampleProcess.IsSteadyState v₀ :=
  (Process.matchingRate_steadyState sampleProcess).1

-- Concavity of the contact function in its first argument, between `1` and `3`.
example : (contactFunction 1 1 + contactFunction 3 1) / 2 ≤ contactFunction 2 1 := by
  have h := (matchingFunction_concave_constantReturns.1.1 1 one_pos).2.2
    (by norm_num : (1 : ℝ) ∈ Ioi 0) (by norm_num : (3 : ℝ) ∈ Ioi 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  norm_num at h
  linarith

-- The contact function is homogeneous of degree one.
example : contactFunction 2 6 = 2 * contactFunction 1 3 := by
  have h := matchingFunction_concave_constantReturns.1.2.2 2 two_pos 1 one_pos 3 (by norm_num)
  norm_num at h
  exact h

-- For the second process, the contact rate `Φ(α u, γ v)` tends to the application rate `α u = 2`
-- as the vacancies `v` grow.
example : Tendsto (fun v => contactFunction (1 * 2) (3 * v)) atTop (𝓝 2) := by
  have h := (matchingFunction_concave_constantReturns.2 sampleProcess).2.2.2.2.2.2.2.2.1
  norm_num [sampleProcess] at h ⊢
  exact h

end DomainsTest.Economics.Labor.TelephoneLineMatchingRate
