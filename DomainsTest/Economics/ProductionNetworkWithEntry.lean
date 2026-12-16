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

For arbitrary real parameters, with no sign or range conditions:

* a firm that does not operate (`θ_j = 0`) produces nothing, whatever its inputs;
* the allocation in which no firm operates and nothing is produced, used or consumed is
  feasible;
* an efficient allocation is feasible and gives at least the consumption of that allocation.

Outside the model's conditions, with one firm, a negative taste weight `β = -1`, `σ = 1 / 2` and
a negative fixed cost, the connection from the firm to itself is active when the firm operates,
and the allocation in which it does not operate is feasible.

Under the model's conditions, `productionNetworkWithEntry` is `cesProductionNetworkWithEntry`
of the same parameters.
-/

@[expose] public section

namespace WantedExt.Economics.ProductionNetworkWithEntryWanted.Tests

open scoped BigOperators

section General

variable (n : ℕ) (β : Fin n → ℝ) (σ : ℝ) (f : Fin n → ℝ) (Ω : Fin n → Fin n → ℝ)
  (ε : Fin n → ℝ) (α : Fin n → ℝ) (A : ℝ) (z : Fin n → ℝ)

-- A firm that does not operate produces nothing.
example (j : Fin n) (x : Fin n → ℝ) (l : ℝ) :
    (cesProductionNetworkWithEntry n β σ f Ω ε α A z).1.output j x l 0 = 0 := by
  rw [(cesProductionNetworkWithEntry n β σ f Ω ε α A z).2.2.1]
  simp

-- The allocation in which no firm operates and nothing is produced, used or consumed is
-- feasible.
theorem zero_feasible :
    (cesProductionNetworkWithEntry n β σ f Ω ε α A z).1.Feasible 0 0 0 0 := by
  have hout := (cesProductionNetworkWithEntry n β σ f Ω ε α A z).2.2.1
  rw [(cesProductionNetworkWithEntry n β σ f Ω ε α A z).2.2.2.2.1]
  refine ⟨fun _ => le_rfl, fun _ _ => le_rfl, fun _ => le_rfl, fun _ => Or.inl rfl,
    fun j => ?_, by simp⟩
  rw [hout]
  simp

-- An efficient allocation is feasible and gives at least the consumption of the allocation
-- in which no firm operates.
example (c : Fin n → ℝ) (x : Fin n → Fin n → ℝ) (l θ : Fin n → ℝ)
    (h : (cesProductionNetworkWithEntry n β σ f Ω ε α A z).1.IsEfficient c x l θ) :
    (cesProductionNetworkWithEntry n β σ f Ω ε α A z).1.Feasible c x l θ ∧
      (cesProductionNetworkWithEntry n β σ f Ω ε α A z).1.consumption 0 ≤
        (cesProductionNetworkWithEntry n β σ f Ω ε α A z).1.consumption c := by
  rw [(cesProductionNetworkWithEntry n β σ f Ω ε α A z).2.2.2.2.2] at h
  exact ⟨h.1, h.2 0 0 0 0 (zero_feasible n β σ f Ω ε α A z)⟩

end General

section OutsideTheModel

/-- One firm with taste weight `β = -1`, `σ = 1 / 2`, fixed cost `f = -1`, self-connection of
intensity `1`, `ε = 2`, `α = 1 / 2`, `A = 1` and `z = 1`: parameters that violate the
model's conditions on `β`, `σ` and `f`. -/
noncomputable abbrev oneFirm :=
  cesProductionNetworkWithEntry 1 (fun _ => -1) (1 / 2) (fun _ => -1) (fun _ _ => 1)
    (fun _ => 2) (fun _ => 1 / 2) 1 (fun _ => 1)

-- The connection from the firm to itself is active when the firm operates.
example : oneFirm.1.Active (fun _ => 1) 0 0 := by
  rw [oneFirm.2.2.2.1]
  norm_num

-- The allocation in which the firm does not operate is feasible.
example : oneFirm.1.Feasible 0 0 0 0 :=
  zero_feasible 1 (fun _ => -1) (1 / 2) (fun _ => -1) (fun _ _ => 1) (fun _ => 2)
    (fun _ => 1 / 2) 1 (fun _ => 1)

end OutsideTheModel

-- Under the model's conditions, the production network with entry is the general
-- construction of the same parameters.
example (n : ℕ) (β : Fin n → ℝ) (hβ : ∀ j, 0 ≤ β j) (σ : ℝ) (hσ : 1 < σ)
    (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j) (Ω : Fin n → Fin n → ℝ) (hΩ : ∀ i j, 0 ≤ Ω i j)
    (hΩpos : ∀ j, 0 < ∑ i, Ω i j) (ε : Fin n → ℝ) (hε : ∀ j, 1 < ε j)
    (α : Fin n → ℝ) (hα : ∀ j, 0 < 1 - α j ∧ 1 - α j < 1) (A : ℝ) (hA : 0 < A)
    (z : Fin n → ℝ) (hz : ∀ j, 0 < z j) :
    productionNetworkWithEntry n β hβ σ hσ f hf Ω hΩ hΩpos ε hε α hα A hA z hz =
      cesProductionNetworkWithEntry n β σ f Ω ε α A z :=
  rfl

end WantedExt.Economics.ProductionNetworkWithEntryWanted.Tests
