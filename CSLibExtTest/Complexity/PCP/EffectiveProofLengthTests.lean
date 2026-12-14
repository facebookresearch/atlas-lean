/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.PCP.EffectiveProofLength

/-!
# Tests of the effective proof length of adaptive PCP verifiers

A verifier with one random bit and one query: on the string `ρ`, it queries position `0` if
`ρ 0` is `true` and position `1` otherwise, and accepts exactly when the answer is `true`. Its
trees have depth `1`, the positions that it can query are `0` and `1`, which are two of the at
most `2 ^ (1 + 1) = 4` allowed positions, and a proof of length `4` suffices.
-/

namespace CSLibExtTest.Complexity.PCP.EffectiveProofLength

open StatMech.OSSS Cslib.Complexity.PCP

/-- The verifier on one coin that queries position `0` or position `1` of a proof. -/
def verifier (ρ : Fin 1 → Bool) : DecisionTree ℕ :=
  .node (if ρ 0 then 0 else 1) (.leaf true) (.leaf false)

theorem depth_verifier (ρ : Fin 1 → Bool) : (verifier ρ).depth ≤ 1 := by
  simp [verifier, DecisionTree.depth]

theorem queryable_verifier :
    (⋃ ρ, ⋃ π : ℕ → Bool, (↑((verifier ρ).queried π) : Set ℕ)) = {0, 1} := by
  ext p
  simp only [Set.mem_iUnion, Finset.mem_coe, verifier, DecisionTree.queried, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨ρ, π, hp⟩
    split_ifs at hp <;> simp_all
  · rintro (rfl | rfl)
    · exact ⟨fun _ => true, fun _ => true, by simp⟩
    · exact ⟨fun _ => false, fun _ => true, by simp⟩

theorem encard_queryable_verifier :
    (⋃ ρ, ⋃ π : ℕ → Bool, (↑((verifier ρ).queried π) : Set ℕ)).encard = 2 := by
  rw [queryable_verifier, Set.encard_pair (by norm_num)]

/-- The bound for this verifier: at most `2 ^ (1 + 1)` positions. -/
example : (⋃ ρ, ⋃ π : ℕ → Bool, (↑((verifier ρ).queried π) : Set ℕ)).encard ≤ 2 ^ (1 + 1) :=
  (effective_proof_length verifier depth_verifier).1

/-- A short-proof verifier for it, on `Fin 4`. -/
example : ∃ T' : (Fin 1 → Bool) → DecisionTree (Fin (2 ^ (1 + 1))),
    (∀ ρ, (T' ρ).depth ≤ 1) ∧
    (∀ π : ℕ → Bool, ∃ π' : Fin (2 ^ (1 + 1)) → Bool,
      ∀ ρ, (T' ρ).eval π' = (verifier ρ).eval π) ∧
    (∀ π' : Fin (2 ^ (1 + 1)) → Bool, ∃ π : ℕ → Bool,
      ∀ ρ, (verifier ρ).eval π = (T' ρ).eval π') :=
  (effective_proof_length verifier depth_verifier).2

end CSLibExtTest.Complexity.PCP.EffectiveProofLength
