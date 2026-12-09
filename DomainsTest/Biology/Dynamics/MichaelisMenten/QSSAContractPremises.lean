/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.MichaelisMenten.QSSAContractPremises

/-! Tests for satisfiability of the Michaelis–Menten QSSA trajectory premises: on the
concrete parameter set `k₁ = kb = k₂ = s₀ = T = 1`, `e₀ = 1/100`, each clause of
`contract_premises_satisfiable` holds with a real-time window of positive length `300`;
the witnesses are evaluated at interior points, and the premises are also instantiated
with no backward rate (`kb = 0`). -/

namespace DomainsTest.Biology.Dynamics.MichaelisMenten.QSSAContractPremises

open MathlibExt.Biology.Dynamics.MichaelisMenten
open Domains.Biology.Dynamics.MichaelisMenten.QSSAContractPremises

/-! ### The concrete instance -/

/-- The real-time window has positive length `300` on the concrete instance. -/
theorem window_length : slowTimeScale 1 1 1 1 (1 / 100) * (1 : ℝ) = 300 := by
  norm_num [slowTimeScale, michaelisConstant]

/-- Reduced clause: a positive reduced solution through `u 0 = 1` exists on `[0, 1]`. -/
theorem reduced_clause_concrete :
    ∃ u : ℝ → ℝ, IsReducedSolutionOn 1 1 1 1 (1 : ℝ) u ∧ ∀ θ : ℝ, 0 ≤ θ → 0 < u θ :=
  (contract_premises_satisfiable 1 1 1 1 (1 / 100) 1 one_pos zero_le_one one_pos one_pos
    (by norm_num)).1

/-- The reduced witness starts at `1` and is positive at the interior slow time `θ = 1/2`. -/
example : ∃ u : ℝ → ℝ, u 0 = 1 ∧ 0 < u (1 / 2) := by
  obtain ⟨u, hu, hpos⟩ := reduced_clause_concrete
  exact ⟨u, hu.initial, hpos (1 / 2) (by norm_num)⟩

/-- Full clause: a solution with the standard data and the physical bounds on `[0, 300]`. -/
theorem full_clause_concrete :
    ∃ s c : ℝ → ℝ,
      IsSolutionOn 1 1 1 (1 / 100) (slowTimeScale 1 1 1 1 (1 / 100) * 1) s c ∧
      s 0 = 1 ∧ c 0 = 0 ∧
      ∀ t ∈ Set.Icc 0 (slowTimeScale 1 1 1 1 (1 / 100) * 1),
        0 < s t ∧ 0 ≤ c t ∧ c t ≤ 1 / 100 :=
  (contract_premises_satisfiable 1 1 1 1 (1 / 100) 1 one_pos zero_le_one one_pos one_pos
    (by norm_num)).2.1

/-- The full witnesses have the standard data and satisfy the bounds at `t = 150`. -/
example : ∃ s c : ℝ → ℝ, s 0 = 1 ∧ c 0 = 0 ∧ 0 < s 150 ∧ 0 ≤ c 150 ∧ c 150 ≤ 1 / 100 := by
  obtain ⟨s, c, -, hs0, hc0, hbds⟩ := full_clause_concrete
  have hmem : (150 : ℝ) ∈ Set.Icc 0 (slowTimeScale 1 1 1 1 (1 / 100) * 1) := by
    rw [window_length]
    exact ⟨by norm_num, by norm_num⟩
  obtain ⟨h1, h2, h3⟩ := hbds 150 hmem
  exact ⟨s, c, hs0, hc0, h1, h2, h3⟩

/-- Window clause: positive length and nonempty sub-windows for every `δ ∈ (0, 1]`. -/
theorem window_clause_concrete :
    0 < slowTimeScale 1 1 1 1 (1 / 100) * (1 : ℝ) ∧
      ∀ δ ∈ Set.Ioc 0 (1 : ℝ),
        (Set.Icc (0 : ℝ) 1).Nonempty ∧ (Set.Icc δ 1).Nonempty :=
  (contract_premises_satisfiable 1 1 1 1 (1 / 100) 1 one_pos zero_le_one one_pos one_pos
    (by norm_num)).2.2 one_pos

/-- At the interior point `δ = 1/2`, both windows are nonempty. -/
example : (Set.Icc (0 : ℝ) 1).Nonempty ∧ (Set.Icc (1 / 2 : ℝ) 1).Nonempty :=
  window_clause_concrete.2 (1 / 2) ⟨by norm_num, by norm_num⟩

/-- At `δ = T = 1`, both windows are nonempty, via the theorem's window clause. -/
example : (Set.Icc (0 : ℝ) 1).Nonempty ∧ (Set.Icc (1 : ℝ) 1).Nonempty :=
  window_clause_concrete.2 1 ⟨one_pos, le_rfl⟩

/-- The premises also hold with no backward rate (`kb = 0`): the reduced trajectory exists
and the real-time window has positive length. -/
example :
    (∃ u : ℝ → ℝ, IsReducedSolutionOn 1 0 1 1 (1 : ℝ) u ∧ ∀ θ : ℝ, 0 ≤ θ → 0 < u θ) ∧
      0 < slowTimeScale 1 0 1 1 (1 / 100) * (1 : ℝ) := by
  have h := contract_premises_satisfiable 1 0 1 1 (1 / 100) 1 one_pos le_rfl one_pos one_pos
    (by norm_num)
  exact ⟨h.1, (h.2.2 one_pos).1⟩

end DomainsTest.Biology.Dynamics.MichaelisMenten.QSSAContractPremises
