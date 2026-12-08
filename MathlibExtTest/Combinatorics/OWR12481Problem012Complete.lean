/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.OWR12481Problem012Complete
import Mathlib.GroupTheory.Perm.Fin

open MathlibExt.Combinatorics.OWR12481Problem012Wanted

namespace MathlibExtTest.Combinatorics.OWR12481Problem012Complete

/-- Positive test: `conjecture_refuted` establishes the negation of Friedgut's `t`-coset
partition refinement conjecture. -/
example : ¬ conjecture :=
  conjecture_refuted

/-- Positive test: `conjecture_refuted` yields a concrete `n, t` with `1 ≤ t ≤ n` and a
`t`-coset partition of `S_n` refining no `(t - 1)`-coset partition. -/
example : ∃ n t : ℕ, 1 ≤ t ∧ t ≤ n ∧ ∃ P : Set (Set (Equiv.Perm (Fin n))),
    IsTCosetPartition n t P ∧ ∀ Q, IsTCosetPartition n (t - 1) Q → ¬ Refines P Q := by
  have h := conjecture_refuted
  unfold conjecture at h
  push Not at h
  exact h

/-- Genuine negative boundary test: at the boundary `t = 1` (for any `n ≥ 1`), every
`1`-coset partition of `S_n` trivially refines the singleton `0`-coset partition `{Set.univ}`,
so no counterexample can occur at `t = 1`. -/
example (n : ℕ) (P : Set (Set (Equiv.Perm (Fin n))))
    (_ : IsTCosetPartition n 1 P) :
    ∃ Q, IsTCosetPartition n 0 Q ∧ Refines P Q := by
  refine ⟨{Set.univ}, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro X rfl
    exact ⟨Fin.elim0, Fin.elim0, Function.injective_of_subsingleton _,
      Function.injective_of_subsingleton _, by ext σ; simp⟩
  · exact Set.pairwiseDisjoint_singleton _ _
  · simp
  · intro X _
    exact ⟨Set.univ, Set.mem_singleton _, Set.subset_univ _⟩

end MathlibExtTest.Combinatorics.OWR12481Problem012Complete
