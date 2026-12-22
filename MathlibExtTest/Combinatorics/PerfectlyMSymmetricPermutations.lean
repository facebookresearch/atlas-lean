/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PerfectlyMSymmetricPermutations
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Tests for perfectly m-symmetric permutations

The tests check two-pattern balance on four symbols, distinguish the identity's pattern counts,
and refute the claim that every threshold above three has perfectly m-symmetric witnesses
of unbounded size.
-/

namespace MathlibExtTest.Combinatorics.PerfectlyMSymmetricPermutations

open MathlibExt.Combinatorics.PerfectlyMSymmetricPermutationsWanted

example : IsPerfectlyMSymmetric 2 4 (Equiv.swap 0 2) := by
  simp only [IsPerfectlyMSymmetric, patternCount, IsPatternOccurrence, StrictMono,
    Nat.card_eq_fintype_card]
  decide +kernel

example : patternCount 2 4 (Equiv.refl _) (Equiv.refl _) = 6 := by
  simp only [patternCount, IsPatternOccurrence, StrictMono, Nat.card_eq_fintype_card]
  decide +kernel

example : ¬ IsPerfectlyMSymmetric 2 4 (Equiv.refl _) := by
  simp only [IsPerfectlyMSymmetric, patternCount, IsPatternOccurrence, StrictMono,
    Nat.card_eq_fintype_card]
  decide +kernel

example : ¬ (∀ m : ℕ, 3 < m → ∀ N : ℕ,
    ∃ n : ℕ, ∃ p : Equiv.Perm (Fin n), N ≤ n ∧ IsPerfectlyMSymmetric m n p) := by
  classical
  intro h
  apply conjecture_refuted
  intro m hm
  refine ⟨?_, ?_⟩
  · obtain ⟨n, p, _, hp⟩ := h m hm 0
    exact ⟨n, p, hp⟩
  · intro hf
    obtain ⟨n, p, hn, hp⟩ := h m hm (hf.toFinset.sup (fun q => q.1) + 1)
    have hmem : Sigma.mk n p ∈ hf.toFinset := hf.mem_toFinset.mpr hp
    have hbound := Finset.le_sup (f := fun q : Sigma (fun n : ℕ => Equiv.Perm (Fin n)) => q.1) hmem
    change n ≤ hf.toFinset.sup (fun q => q.1) at hbound
    omega

end MathlibExtTest.Combinatorics.PerfectlyMSymmetricPermutations
