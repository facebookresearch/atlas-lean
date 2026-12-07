/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Finite.Lattice
public import MathlibExt.Combinatorics.Enumerative.MinimalDescentPermutationsBasis

/-!
# The basis of a class of permutations

A class of permutations, here a predicate `C` on the permutations of `Fin n` for every `n`, is
closed under patterns when every pattern of a permutation of the class is in the class. Its basis
is the set of the permutations outside the class all of whose patterns with fewer entries are in
the class. This file proves that every permutation outside the class contains an element of the
basis, so that a class closed under patterns is the class of the permutations that avoid its basis,
and that a basis whose elements have boundedly many entries is finite.
-/

@[expose] public section

namespace MetaMathlibExt

open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted (HasPattern)

-- Every permutation outside `C` contains a permutation outside `C` all of whose patterns with fewer
-- entries are in `C`.
theorem exists_basis_hasPattern (C : ∀ n : ℕ, Equiv.Perm (Fin n) → Prop) :
    ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)), ¬ C n σ →
      ∃ (m : ℕ) (β : Equiv.Perm (Fin m)), (¬ C m β ∧ ∀ (j : ℕ) (π : Equiv.Perm (Fin j)),
        j < m → HasPattern β π → C j π) ∧ HasPattern σ β := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro σ hσ
    by_cases h : ∃ k < n, ∃ π : Equiv.Perm (Fin k), HasPattern σ π ∧ ¬ C k π
    · obtain ⟨k, hk, π, hπ, hCπ⟩ := h
      obtain ⟨m, β, hβ, hπβ⟩ := ih k hk π hCπ
      exact ⟨m, β, hβ, hasPattern_trans hπ hπβ⟩
    · push Not at h
      exact ⟨n, σ, ⟨hσ, fun j π hj hπ => h j hj π hπ⟩, hasPattern_refl σ⟩

-- A class closed under patterns is the class of the permutations that avoid its basis.
theorem mem_iff_forall_basis_not_hasPattern (C : ∀ n : ℕ, Equiv.Perm (Fin n) → Prop)
    (hC : ∀ (n m : ℕ) (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin m)), C n σ →
      HasPattern σ π → C m π) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    C n σ ↔ ∀ (m : ℕ) (β : Equiv.Perm (Fin m)), (¬ C m β ∧ ∀ (j : ℕ) (π : Equiv.Perm (Fin j)),
      j < m → HasPattern β π → C j π) → ¬ HasPattern σ β := by
  constructor
  · intro h m β hβ hσβ
    exact hβ.1 (hC n m σ β h hσβ)
  · intro h
    by_contra hσ
    obtain ⟨m, β, hβ, hσβ⟩ := exists_basis_hasPattern C σ hσ
    exact h m β hβ hσβ

-- A basis whose elements have at most `B` entries is finite.
theorem finite_basis_of_le (C : ∀ n : ℕ, Equiv.Perm (Fin n) → Prop) (B : ℕ)
    (hB : ∀ (m : ℕ) (β : Equiv.Perm (Fin m)), (¬ C m β ∧ ∀ (j : ℕ) (π : Equiv.Perm (Fin j)),
      j < m → HasPattern β π → C j π) → m ≤ B) :
    {x : Σ m, Equiv.Perm (Fin m) | ¬ C x.1 x.2 ∧ ∀ (j : ℕ) (π : Equiv.Perm (Fin j)),
      j < x.1 → HasPattern x.2 π → C j π}.Finite := by
  refine (Set.Finite.biUnion
    (t := fun k => Set.range fun β : Equiv.Perm (Fin k) => (⟨k, β⟩ : Σ k, Equiv.Perm (Fin k)))
    (Finset.range (B + 1)).finite_toSet fun k _ => Set.finite_range _).subset ?_
  rintro ⟨k, β⟩ hβ
  have := hB k β hβ
  simp only [Set.mem_iUnion, Set.mem_range, Finset.coe_range, Set.mem_Iio]
  exact ⟨k, by omega, β, rfl⟩

end MetaMathlibExt
