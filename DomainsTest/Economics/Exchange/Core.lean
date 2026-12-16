/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.Exchange.Core
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the core of an exchange economy

In `economy`, two traders each own one unit of a single good and value a bundle by its quantity.
These utilities are locally nonsatiated, and at the price $1$ the endowments form a competitive
equilibrium with free disposal, so by `isInCore_of_isCompetitiveEquilibrium` they lie in the core;
they are then Pareto efficient and individually rational. Giving both units to the first trader is
feasible but not in the core: the second trader alone blocks it by keeping their endowment.
-/

namespace DomainsTest.Economics.Exchange.Core

open MathlibExt.Economics MathlibExt.Economics.ExchangeEconomy

/-- Two traders and one good: each trader owns one unit and values a bundle by its quantity. -/
noncomputable def economy : ExchangeEconomy (Fin 2) Unit where
  endowment _ := fun _ => 1
  utility _ z := z ()

/-- Valuing a bundle by its quantity is locally nonsatiated on the nonnegative orthant. -/
theorem locallyNonsatiated_economy (i : Fin 2) :
    Consumer.LocallyNonsatiated (economy.utility i) {z | 0 ≤ z} := by
  intro x hx ε hε
  refine ⟨fun _ => x () + ε / 2, fun _ => ?_, ?_, ?_⟩
  · have := hx (); linarith
  · rw [dist_pi_lt_iff hε]
    intro u
    rw [Real.dist_eq]
    rw [abs_lt]
    constructor <;> linarith
  · change x () < x () + ε / 2
    linarith

/-- At the price $1$, the endowments form a competitive equilibrium with free disposal. -/
theorem isCompetitiveEquilibrium_endowment :
    economy.IsCompetitiveEquilibrium (fun _ => 1) economy.endowment := by
  refine ⟨fun i _ => by simp [economy], fun _ => by norm_num, fun i => ⟨⟨?_, ?_⟩, ?_⟩, fun l => ?_⟩
  · intro _
    simp [economy]
  · exact le_rfl
  · rintro y ⟨-, hy⟩
    simpa [economy, dotProduct] using hy
  · simp [allocationExcess]

/-- The endowments lie in the core, are Pareto efficient, and are individually rational. -/
example : economy.IsInCore economy.endowment ∧ economy.IsParetoEfficient economy.endowment ∧
    ∀ i, economy.utility i (economy.endowment i) ≤ economy.utility i (economy.endowment i) := by
  have h := economy.isInCore_of_isCompetitiveEquilibrium locallyNonsatiated_economy
    isCompetitiveEquilibrium_endowment
  exact ⟨h, economy.isParetoEfficient_of_isInCore h,
    economy.utility_endowment_le_of_isInCore (fun _ _ => by simp [economy]) h⟩

/-- Giving both units to the first trader is feasible, but the second trader blocks it alone, so
it is not in the core. -/
example : economy.IsFeasible (fun i _ => if i = 0 then 2 else 0) ∧
    ¬ economy.IsInCore (fun i _ => if i = 0 then 2 else 0) := by
  have hfeas : economy.IsFeasible (fun i _ => if i = 0 then 2 else 0) := by
    refine ⟨fun i _ => by fin_cases i <;> norm_num, fun _ => ?_⟩
    simp [economy]
  refine ⟨hfeas, fun h => h.2 {1} ⟨economy.endowment, fun _ _ _ => by simp [economy], le_rfl,
    fun k hk => ?_, 1, Finset.mem_singleton_self 1, ?_⟩⟩
  · rw [Finset.mem_singleton.mp hk]
    simp [economy]
  · simp [economy]

end DomainsTest.Economics.Exchange.Core
