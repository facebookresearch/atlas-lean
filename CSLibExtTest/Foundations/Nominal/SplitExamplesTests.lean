/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Nominal.SplitExamplesDistinctTuples
import CSLibExt.Foundations.Nominal.SplitExamplesFiniteSets
import CSLibExt.Foundations.Nominal.SplitExamplesRationals
import Mathlib.Tactic.NormNum

namespace Cslib.Nominal.SplitExamples.Tests

open scoped Pointwise

/-! ### Example 6 -/

section DistinctTuples

open DistinctTuples

-- `S^(k)` has `k!` elements: the six orderings of three atoms when `k = 3`.
example : (tuplesIn 3 ({0, 1, 2} : Finset ℕ)).ncard = 6 := by
  rw [ncard_tuplesIn (by decide)]
  decide

-- The family has two orbits for `k = 2`, and not one.
example : HasAtMostOrbits (Equiv.Perm ℕ) (family ℕ 2) 2 := hasAtMostOrbits_family
example : ¬HasAtMostOrbits (Equiv.Perm ℕ) (family ℕ 2) 1 :=
  not_hasAtMostOrbits_family_one (by decide)

-- Any subset of `S^(k)`, here the empty one and the whole one, defines a split.
example : IsSplit (family ℕ 2) ∅ Set.univ := by
  have h := isSplit_of_subset_tuplesIn (k := 2) (S := ({0, 1} : Finset ℕ)) (by decide)
    (Set.empty_subset _)
  rwa [Set.compl_empty] at h

example : IsSplit (family ℕ 2) (tuplesIn 2 ({0, 1} : Finset ℕ))ᶜ (tuplesIn 2 {0, 1}) :=
  isSplit_compl_of_subset_tuplesIn (by decide) subset_rfl

-- Splits of subsets of `S^(k)` in one orbit are related by a permutation preserving `S`.
example {K K' : Set (Fin 2 ↪ ℕ)} (hK : K ⊆ tuplesIn 2 {0, 1}) (hK' : K' ⊆ tuplesIn 2 {0, 1})
    (h : (K', K'ᶜ) ∈ MulAction.orbit (Equiv.Perm ℕ) (K, Kᶜ)) :
    ∃ σ : Equiv.Perm ℕ, (∀ a, σ a ∈ ({0, 1} : Finset ℕ) ↔ a ∈ ({0, 1} : Finset ℕ)) ∧ σ • K = K' :=
  exists_preserving_perm_of_mem_orbit (by decide) hK hK' h

-- For `k = 3` the lower bound `2^(3!) / 3! = 64 / 6` forces at least eleven orbits of splits.
example {l : ℕ} (h : HasAtMostOrbits (Equiv.Perm ℕ) (splitSet (family ℕ 3)) l) : 11 ≤ l := by
  have := two_pow_factorial_le_factorial_mul h
  norm_num [Nat.factorial] at this
  omega

example {l : ℕ} (h : HasAtMostOrbits (Equiv.Perm ℕ) (splitSet (family ℕ 3)) l) :
    2 ^ Nat.factorial 3 / Nat.factorial 3 ≤ l :=
  two_pow_factorial_div_factorial_le h

-- Every split for `k = 1` is `(K, X \ K)` or `(X \ K, K)` with `K ⊆ S^(1)`, `|S| = 1`.
example {U V : Set (Fin 1 ↪ ℕ)} (h : IsSplit (family ℕ 1) U V) :
    ∃ S : Finset ℕ, S.card = 1 ∧ ∃ K ⊆ tuplesIn 1 S, (U = K ∧ V = Kᶜ) ∨ (U = Kᶜ ∧ V = K) :=
  exists_eq_of_isSplit le_rfl h

-- Lemma 1 bounds the orbits of the splits from above.
example : HasAtMostOrbits (Equiv.Perm ℕ) (splitSet (family ℕ 2)) (splitOrbitBound 2 2) :=
  hasAtMostOrbits_splitSet_splitOrbitBound

end DistinctTuples

/-! ### Example 7 -/

section FiniteSets

open FiniteSets

-- `E_{0,1}` contains `∅` and `{0, 1}`; `D_{0,1}` contains `{0}`.
example : (∅ : Finset ℕ) ∈ agreeSet 0 1 := empty_mem_agreeSet 0 1
example : ({0, 1} : Finset ℕ) ∈ agreeSet 0 1 := by simp [mem_agreeSet]
example : ({0} : Finset ℕ) ∈ disagreeSet 0 1 := by simp [mem_disagreeSet]

example : HasAtMostOrbits (Equiv.Perm ℕ) (family ℕ) 2 := hasAtMostOrbits_family
example : ¬HasAtMostOrbits (Equiv.Perm ℕ) (family ℕ) 1 := not_hasAtMostOrbits_family_one

-- The single split `(X, ∅)` has minimal witnesses of every size `n ≥ 2`.
example : IsSplit (family ℕ) Set.univ ∅ := isSplit_univ_empty (by decide : (0 : ℕ) ≠ 1)
example : (chain (Function.Embedding.refl ℕ) 5).card = 5 := card_chain (by decide)
example : (↑(chain (Function.Embedding.refl ℕ) 5) : Set (Set (Finset ℕ))) ∈ minimalCovers ℕ :=
  chain_mem_minimalCovers (by decide)
example : ¬OrbitFinite (Equiv.Perm ℕ) ℕ (minimalCovers ℕ) := not_orbitFinite_minimalCovers

-- For lengths `n, m ≥ 2`, chains of equal length share an orbit and distinct lengths do not.
example : (↑(chain (Function.Embedding.refl ℕ) 4) : Set (Set (Finset ℕ))) ∈
    MulAction.orbit (Equiv.Perm ℕ) (↑(chain (Infinite.natEmbedding ℕ) 4)) :=
  (chain_mem_orbit_iff _ _ (by decide) (by decide)).mpr rfl
example : (↑(chain (Function.Embedding.refl ℕ) 4) : Set (Set (Finset ℕ))) ∉
    MulAction.orbit (Equiv.Perm ℕ) (↑(chain (Function.Embedding.refl ℕ) 3)) := fun h =>
  absurd ((chain_mem_orbit_iff _ _ (by decide) (by decide)).mp h) (by decide)

-- Strong minimality: it holds for `n = 3` and fails for `n = 2`.
example (V : Set (Finset ℕ)) :
    ¬IsSplit (family ℕ)
      (⋃₀ ((↑(chain (Function.Embedding.refl ℕ) 3) : Set (Set (Finset ℕ))) \
        {disagreeSet 1 2})) V :=
  not_isSplit_sUnion_diff_chain le_rfl (disagreeSet_mem_chain (i := 1) (by decide)) V

example : IsSplit (family ℕ)
    (⋃₀ ((↑(chain (Function.Embedding.refl ℕ) 2) : Set (Set (Finset ℕ))) \ {disagreeSet 0 1}))
    (disagreeSet 0 1) :=
  isSplit_sUnion_diff_chain_two

example : IsSplit (family ℕ)
    (⋃₀ ((↑(chain (Function.Embedding.refl ℕ) 2) : Set (Set (Finset ℕ))) \ {agreeSet 0 1}))
    (agreeSet 0 1) :=
  isSplit_sUnion_diff_chain_two'

end FiniteSets

/-! ### Example 8 -/

section Rationals

open Rationals

example : Set.Ioo (0 : ℚ) 1 ∈ family := Or.inr (Or.inl ⟨0, 1, one_pos, rfl⟩)
example : HasAtMostOrbits (ℚ ≃o ℚ) family 5 := hasAtMostOrbits_family
example : ¬HasAtMostOrbits (ℚ ≃o ℚ) family 4 := not_hasAtMostOrbits_family_four

-- A finite set and its complement, in both orders.
example : IsSplit family ({0, 1, 3} : Set ℚ) ({0, 1, 3} : Set ℚ)ᶜ :=
  isSplit_of_finite (Set.toFinite _)
example : IsSplit family ({0, 1, 3} : Set ℚ)ᶜ ({0, 1, 3} : Set ℚ) :=
  isSplit_compl_of_finite (Set.toFinite _)

-- The empty set is finite, so `(∅, ℚ)` is a split.
example : IsSplit family (∅ : Set ℚ) Set.univ := by
  have h := isSplit_of_finite (Set.finite_empty (α := ℚ))
  rwa [Set.compl_empty] at h

-- Order automorphisms move splits to splits.
example (π : ℚ ≃o ℚ) : π • ((({0, 1} : Set ℚ), ({0, 1} : Set ℚ)ᶜ)) ∈ splitSet family := by
  rw [← smul_splitSet_family π]
  exact Set.smul_mem_smul_set (isSplit_of_finite (Set.toFinite _))

example : ¬HasAtMostOrbits (ℚ ≃o ℚ) (splitSet family) 1000 := not_hasAtMostOrbits_splitSet 1000
example : ¬OrbitFinite (ℚ ≃o ℚ) ℚ (splitSet family) := not_orbitFinite_splitSet

end Rationals

end Cslib.Nominal.SplitExamples.Tests
