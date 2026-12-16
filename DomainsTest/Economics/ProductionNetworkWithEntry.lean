/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ProductionNetworkWithEntry

/-!
# Tests for the production network with entry

For arbitrary parameters satisfying the hypotheses:

* a firm that does not operate (`θ_j = 0`) produces nothing, whatever its inputs;
* the allocation in which no firm operates and nothing is produced, used or consumed is
  feasible;
* an efficient allocation is feasible and gives at least the consumption of that allocation.

For two firms with all potential connections of intensity `1`, the connection from firm `0` to
firm `1` is active when both firms operate and inactive when firm `1` does not.
-/

@[expose] public section

namespace WantedExt.Economics.ProductionNetworkWithEntryWanted.Tests

open scoped BigOperators

section General

variable (n : ℕ) (β : Fin n → ℝ) (hβ : ∀ j, 0 ≤ β j) (σ : ℝ) (hσ : 1 < σ)
  (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j) (Ω : Fin n → Fin n → ℝ) (hΩ : ∀ i j, 0 ≤ Ω i j)
  (hΩpos : ∀ j, 0 < ∑ i, Ω i j) (ε : Fin n → ℝ) (hε : ∀ j, 1 < ε j)
  (α : Fin n → ℝ) (hα : ∀ j, 0 < 1 - α j ∧ 1 - α j < 1) (A : ℝ) (hA : 0 < A)
  (z : Fin n → ℝ) (hz : ∀ j, 0 < z j)

-- A firm that does not operate produces nothing.
example (j : Fin n) (x : Fin n → ℝ) (l : ℝ) :
    (productionNetworkWithEntry n β hβ σ hσ f hf Ω hΩ hΩpos ε hε α hα A hA z hz).1.output
      j x l 0 = 0 := by
  rw [(productionNetworkWithEntry n β hβ σ hσ f hf Ω hΩ hΩpos ε hε α hα A hA z hz).2.2.1]
  simp

-- The allocation in which no firm operates and nothing is produced, used or consumed is
-- feasible.
theorem zero_feasible :
    (productionNetworkWithEntry n β hβ σ hσ f hf Ω hΩ hΩpos ε hε α hα A hA z hz).1.Feasible
      0 0 0 0 := by
  have hout := (productionNetworkWithEntry n β hβ σ hσ f hf Ω hΩ hΩpos ε hε α hα A hA z
    hz).2.2.1
  rw [(productionNetworkWithEntry n β hβ σ hσ f hf Ω hΩ hΩpos ε hε α hα A hA z hz).2.2.2.2.1]
  refine ⟨fun _ => le_rfl, fun _ _ => le_rfl, fun _ => le_rfl, fun _ => Or.inl rfl,
    fun j => ?_, by simp⟩
  rw [hout]
  simp

-- An efficient allocation is feasible and gives at least the consumption of the allocation
-- in which no firm operates.
example (c : Fin n → ℝ) (x : Fin n → Fin n → ℝ) (l θ : Fin n → ℝ)
    (h : (productionNetworkWithEntry n β hβ σ hσ f hf Ω hΩ hΩpos ε hε α hα A hA z hz).1.IsEfficient
      c x l θ) :
    (productionNetworkWithEntry n β hβ σ hσ f hf Ω hΩ hΩpos ε hε α hα A hA z hz).1.Feasible
        c x l θ ∧
      (productionNetworkWithEntry n β hβ σ hσ f hf Ω hΩ hΩpos ε hε α hα A hA z hz).1.consumption
          0 ≤
        (productionNetworkWithEntry n β hβ σ hσ f hf Ω hΩ hΩpos ε hε α hα A hA z hz).1.consumption
          c := by
  rw [(productionNetworkWithEntry n β hβ σ hσ f hf Ω hΩ hΩpos ε hε α hα A hA z hz).2.2.2.2.2]
    at h
  exact ⟨h.1, h.2 0 0 0 0 (zero_feasible n β hβ σ hσ f hf Ω hΩ hΩpos ε hε α hα A hA z hz)⟩

end General

section TwoFirms

/-- Two firms with all potential connections of intensity `1` and unit parameters
`β_j = 1`, `σ = 2`, `f_j = 0`, `ε_j = 2`, `α_j = 1 / 2`, `A = 1` and `z_j = 1`. -/
noncomputable abbrev twoFirms :=
  productionNetworkWithEntry 2 (fun _ => 1) (fun _ => zero_le_one) 2 one_lt_two (fun _ => 0)
    (fun _ => le_rfl) (fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ => by simp)
    (fun _ => 2) (fun _ => one_lt_two) (fun _ => 1 / 2) (fun _ => by norm_num) 1 one_pos
    (fun _ => 1) (fun _ => one_pos)

-- The connection from firm `0` to firm `1` is active when both firms operate.
example : twoFirms.1.Active (fun _ => 1) 0 1 := by
  rw [twoFirms.2.2.2.1]
  norm_num

-- It is inactive when firm `1` does not operate.
example : ¬ twoFirms.1.Active ![1, 0] 0 1 := by
  rw [twoFirms.2.2.2.1]
  simp

end TwoFirms

end WantedExt.Economics.ProductionNetworkWithEntryWanted.Tests
