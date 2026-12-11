/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqWilf000100120201210

/-!
# Tests for exchanging 201 and 210 in five-pattern sets

Both equivalences give equality of the combined counts at length six. Concrete
inversion sequences distinguish avoidance of `201` from avoidance of `210` in
each of the two families.

## References

* Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
  (2024), Article A76, Theorem 8.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqWilf000100120201210

open MetaMathlibExt

example :
    invSeqAvoidCount ({![0, 0, 0], ![1, 0, 0], ![1, 0, 1], ![1, 2, 0], ![2, 0, 1]}
      : Set (Fin 3 → ℕ)) 6 +
      invSeqAvoidCount ({![0, 0, 0], ![1, 0, 0], ![1, 1, 0], ![1, 2, 0], ![2, 0, 1]}
        : Set (Fin 3 → ℕ)) 6 =
    invSeqAvoidCount ({![0, 0, 0], ![1, 0, 0], ![1, 0, 1], ![1, 2, 0], ![2, 1, 0]}
      : Set (Fin 3 → ℕ)) 6 +
      invSeqAvoidCount ({![0, 0, 0], ![1, 0, 0], ![1, 1, 0], ![1, 2, 0], ![2, 1, 0]}
        : Set (Fin 3 → ℕ)) 6 :=
  congrArg₂ (· + ·) (congrFun invSeq_wilf_000_100_120_201_210.1 6)
    (congrFun invSeq_wilf_000_100_120_201_210.2 6)

private def firstWitness : Fin 6 → ℕ := ![0, 0, 1, 3, 2, 1]

example : (∀ i, firstWitness i ≤ i) ∧
    (∀ p ∈ ({![0, 0, 0], ![1, 0, 0], ![1, 0, 1], ![1, 2, 0], ![2, 0, 1]}
      : Set (Fin 3 → ℕ)), ¬ InvSeqContainsPattern firstWitness p) ∧
    InvSeqContainsPattern firstWitness ![2, 1, 0] := by
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton,
    invSeqContainsPattern_iff_exists_indices, InvSeqPatternSameOrder]
  decide

private def secondWitness : Fin 6 → ℕ := ![0, 1, 0, 3, 2, 1]

example : (∀ i, secondWitness i ≤ i) ∧
    (∀ p ∈ ({![0, 0, 0], ![1, 0, 0], ![1, 1, 0], ![1, 2, 0], ![2, 0, 1]}
      : Set (Fin 3 → ℕ)), ¬ InvSeqContainsPattern secondWitness p) ∧
    InvSeqContainsPattern secondWitness ![2, 1, 0] ∧
    InvSeqContainsPattern secondWitness ![1, 0, 1] := by
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton,
    invSeqContainsPattern_iff_exists_indices, InvSeqPatternSameOrder]
  decide

end MathlibExtTest.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqWilf000100120201210
