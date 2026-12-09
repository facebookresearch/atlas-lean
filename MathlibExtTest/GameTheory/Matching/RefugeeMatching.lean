/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.RefugeeMatching
import Mathlib.Tactic.FinCases

/-!
# Tests for refugee matching with multidimensional knapsack constraints

* In the source's market, under the true preferences, the source's two matchings
  `μ = (1, 4, 3, 2)` and `μ' = (3, 1, 2, 4)` are individually rational and Pareto-efficient, hence
  chain-efficient: the theorem's impossibility comes from strategy-proofness, not from a lack of
  individually rational and chain-efficient matchings.
* The endowment is individually rational but not chain-efficient: family `0` can move to the empty
  locality `1`, which it prefers.
-/

open MathlibExt.GameTheory.RefugeeMatchingWanted

namespace MathlibExtTest.GameTheory.Matching.RefugeeMatching

private theorem eq_vec (μ : Fin 4 → Fin 5) : μ = ![μ 0, μ 1, μ 2, μ 3] := by
  funext i
  fin_cases i <;> rfl

-- `μ` is Pareto-efficient under the true preferences: no matching Pareto dominates it.
private theorem isParetoEfficient_μ : dktPredicates.IsParetoEfficient dktTrue ![1, 4, 3, 2] := by
  refine ⟨(dktPredicates.matching_iff _).2 fun ℓ => (dktPredicates.canAccommodate_iff _ _).2
    (by revert ℓ; decide), fun ⟨ν, hν, hdom⟩ => ?_⟩
  have key : ∀ a b c e : Fin 5,
      (∀ ℓ d, ((∑ g ∈ assigned ![a, b, c, e] ℓ, dktSize g d : ℕ) : WithTop ℕ) ≤ dktCap ℓ d) →
      ¬ ((∀ f, IsWeakPref (dktTrue f) (![a, b, c, e] f) (![1, 4, 3, 2] f)) ∧
        ∃ f, dktTrue f (![a, b, c, e] f) (![1, 4, 3, 2] f)) := by
    unfold IsWeakPref
    decide
  rw [eq_vec ν] at hν hdom
  exact key _ _ _ _ (fun ℓ => (dktPredicates.canAccommodate_iff _ _).1
    ((dktPredicates.matching_iff _).1 hν ℓ)) ((dktPredicates.pareto_iff _ _ _).1 hdom)

-- `μ'` is Pareto-efficient under the true preferences.
private theorem isParetoEfficient_μ' : dktPredicates.IsParetoEfficient dktTrue ![3, 1, 2, 4] := by
  refine ⟨(dktPredicates.matching_iff _).2 fun ℓ => (dktPredicates.canAccommodate_iff _ _).2
    (by revert ℓ; decide), fun ⟨ν, hν, hdom⟩ => ?_⟩
  have key : ∀ a b c e : Fin 5,
      (∀ ℓ d, ((∑ g ∈ assigned ![a, b, c, e] ℓ, dktSize g d : ℕ) : WithTop ℕ) ≤ dktCap ℓ d) →
      ¬ ((∀ f, IsWeakPref (dktTrue f) (![a, b, c, e] f) (![3, 1, 2, 4] f)) ∧
        ∃ f, dktTrue f (![a, b, c, e] f) (![3, 1, 2, 4] f)) := by
    unfold IsWeakPref
    decide
  rw [eq_vec ν] at hν hdom
  exact key _ _ _ _ (fun ℓ => (dktPredicates.canAccommodate_iff _ _).1
    ((dktPredicates.matching_iff _).1 hν ℓ)) ((dktPredicates.pareto_iff _ _ _).1 hdom)

-- Both are individually rational: each family weakly prefers its locality to its endowment.
example : dktPredicates.IsIndividuallyRational dktTrue ![1, 4, 3, 2] ∧
    dktPredicates.IsIndividuallyRational dktTrue ![3, 1, 2, 4] := by
  refine ⟨(dktPredicates.ir_iff _ _).2 ⟨isParetoEfficient_μ.1, ?_⟩,
    (dktPredicates.ir_iff _ _).2 ⟨isParetoEfficient_μ'.1, ?_⟩⟩ <;>
  · rw [dktPredicates.paretoWeak_iff, dktPredicates.pareto_iff]
    unfold IsWeakPref
    decide

-- Both are chain-efficient, as Pareto-efficient matchings.
example : dktPredicates.IsChainEfficient dktTrue ![1, 4, 3, 2] ∧
    dktPredicates.IsChainEfficient dktTrue ![3, 1, 2, 4] :=
  ⟨dktPredicates.isChainEfficient_of_isParetoEfficient isParetoEfficient_μ,
    dktPredicates.isChainEfficient_of_isParetoEfficient isParetoEfficient_μ'⟩

-- The endowment is not chain-efficient: family `0` moves to locality `1`, which is empty.
example : ¬ dktPredicates.IsChainEfficient dktTrue dktEndow := by
  refine dktPredicates.not_isChainEfficient_of_chain (n := 1) (fams := ![0]) (locs := ![1]) ?_
  rw [Predicates.chain_iff]
  simp only [Predicates.alongside_iff, Predicates.canAccommodate_iff]
  refine ⟨by decide, fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _,
    fun i0 _ => ?_, fun i j hij => ?_, fun il if_ _ _ => ?_⟩
  · obtain rfl : i0 = 0 := Subsingleton.elim _ _
    decide
  · exact absurd hij (by omega)
  · obtain rfl : il = 0 := Subsingleton.elim _ _
    obtain rfl : if_ = 0 := Subsingleton.elim _ _
    decide

end MathlibExtTest.GameTheory.Matching.RefugeeMatching
