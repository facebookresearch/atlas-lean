/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.PermutationClassBasis

/-!
# Tests for the basis of a class of permutations

The increasing permutations, those with no descent, form a class closed under patterns. A
permutation is increasing exactly when it avoids the basis of the class, and the basis is finite,
as its elements are the minimal permutations with one descent, which have at most two entries.
-/

open MetaMathlibExt
open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted (HasPattern)

example {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permDescents σ = 0 ↔ ∀ (m : ℕ) (β : Equiv.Perm (Fin m)), (¬ permDescents β = 0 ∧
      ∀ (j : ℕ) (π : Equiv.Perm (Fin j)), j < m → HasPattern β π → permDescents π = 0) →
        ¬ HasPattern σ β :=
  mem_iff_forall_basis_not_hasPattern (fun _ σ => permDescents σ = 0)
    (fun _ _ _ _ h hπ => Nat.eq_zero_of_le_zero (h ▸ permDescents_le_of_hasPattern hπ)) σ

example : {x : Σ m, Equiv.Perm (Fin m) | ¬ permDescents x.2 = 0 ∧
    ∀ (j : ℕ) (π : Equiv.Perm (Fin j)), j < x.1 → HasPattern x.2 π → permDescents π = 0}.Finite :=
  finite_basis_of_le (fun _ σ => permDescents σ = 0) 2 fun _ β hβ =>
    (((isMinimalWithDescents_iff_basis (d := 1) le_rfl β).2
      ⟨Nat.one_le_iff_ne_zero.2 hβ.1, fun k π hk hπ => by
        have := hβ.2 k π hk hπ
        omega⟩).bounds le_rfl).2

-- The swap of two entries has a descent, so it contains an element of the basis.
example : ∃ (m : ℕ) (β : Equiv.Perm (Fin m)), (¬ permDescents β = 0 ∧
    ∀ (j : ℕ) (π : Equiv.Perm (Fin j)), j < m → HasPattern β π → permDescents π = 0) ∧
      HasPattern (Equiv.swap (0 : Fin 2) 1) β :=
  exists_basis_hasPattern (fun _ σ => permDescents σ = 0) _ (by decide)
