/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.PriceDependentExchangeEconomy

/-!
# Tests for the free disposal Walrasian equilibrium

One agent owns one unit of one good, and its consumption set is the nonnegative half-line. If
it strictly prefers nothing, the price `1` and the endowment form a free disposal Walrasian
equilibrium. If it strictly prefers every consumption, they do not, as the endowment is an
affordable improvement.
-/

namespace DomainsTest.Economics.PriceDependentExchangeEconomy

open WantedExt.Economics.PriceDependentExchangeEconomyWanted

/-- One agent owning one unit of one good, with the nonnegative half-line as consumption set
and the given preference correspondence. -/
private def oneAgent (P : Unit → (Unit → Fin 1 → ℝ) → (Fin 1 → ℝ) → Set (Fin 1 → ℝ))
    (hP : ∀ i x p, P i x p ⊆ {x : Fin 1 → ℝ | ∀ k, 0 ≤ x k}) : ExchangeEconomy Unit 1 where
  consumptionSet _ := {x : Fin 1 → ℝ | ∀ k, 0 ≤ x k}
  endowment _ _ := 1
  preference := P
  consumption_nonneg _ := subset_rfl
  endowment_mem _ _ := zero_le_one
  endowment_ne_zero := by
    intro h
    have := congrFun h 0
    simp at this
  preference_mem := hP

/-- If the agent strictly prefers nothing, the price `1` and the endowment form a free disposal
Walrasian equilibrium. -/
private theorem noPreference_equilibrium :
    (freeDisposalWalrasianEquilibrium Unit 1
        (oneAgent (fun _ _ _ => ∅) (fun _ _ _ => Set.empty_subset _))).1
      (fun _ => 1) (fun _ _ => 1) := by
  rw [(freeDisposalWalrasianEquilibrium Unit 1 _).2]
  refine ⟨⟨fun _ => zero_le_one, by simp⟩, fun _ _ => zero_le_one,
    fun _ => ⟨fun _ => zero_le_one, le_rfl⟩, fun _ => Set.inter_empty _, le_rfl⟩

/-- If the agent strictly prefers every consumption, the price `1` and the endowment do not form
a free disposal Walrasian equilibrium: the endowment is an affordable improvement. -/
private theorem fullPreference_not_equilibrium :
    ¬ (freeDisposalWalrasianEquilibrium Unit 1
        (oneAgent (fun _ _ _ => {x : Fin 1 → ℝ | ∀ k, 0 ≤ x k}) (fun _ _ _ => subset_rfl))).1
      (fun _ => 1) (fun _ _ => 1) := by
  rw [(freeDisposalWalrasianEquilibrium Unit 1 _).2]
  rintro ⟨-, -, -, hpsi, -⟩
  have hmem : (fun _ : Fin 1 => (1 : ℝ)) ∈
      psi (oneAgent (fun _ _ _ => {x : Fin 1 → ℝ | ∀ k, 0 ≤ x k}) (fun _ _ _ => subset_rfl))
        () (fun _ => 1) (fun _ _ => 1) :=
    ⟨⟨fun _ => zero_le_one, le_rfl⟩, fun _ => zero_le_one⟩
  rw [hpsi ()] at hmem
  exact hmem

end DomainsTest.Economics.PriceDependentExchangeEconomy
