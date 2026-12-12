/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SignedPrefixes
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

/-!
# Tests for signed prefixes and bounded orderings

`MathlibExtTest.Geometry.SignedPrefixes.vector` is the family `[1, 1, −1, −1]`.
`MathlibExtTest.Geometry.SignedPrefixes.vector_sign` verifies its signs, and
`MathlibExtTest.Geometry.SignedPrefixes.total_sum` verifies its zero total sum.
`MathlibExtTest.Geometry.SignedPrefixes.signed_prefixes` bounds every signed prefix by one
for every permutation, using one sign assignment per permutation.
`MathlibExtTest.Geometry.SignedPrefixes.identity_prefix_exceeds_bound` shows that the identity
ordering fails at length two. Applying
`MathlibExt.Geometry.SignedPrefixesWanted.exists_ordering_of_signed_prefixes` in
`MathlibExtTest.Geometry.SignedPrefixes.exists_bounded_ordering` gives a bounded unsigned
ordering distinct from the identity.

## Main results

* `MathlibExtTest.Geometry.SignedPrefixes.exists_bounded_ordering`: the concrete family has an
  unsigned ordering with every prefix bounded by one, and that ordering differs from the identity.

## References

Sergei Chobanyan, Levon Chobanyan, Zaza Gorgadze, and Giorgi Ghlonti,
*An Algorithm for Finding a Near-Optimal Rearrangement in the Steinitz Functional*,
Bulletin of TICMI 27(1), 21–27 (2023), Theorem 2.1 and Remark 1, p. 22.
-/

namespace MathlibExtTest.Geometry.SignedPrefixes

open scoped BigOperators

private def vector (i : Fin 4) : ℝ := if i.val < 2 then 1 else -1

private theorem vector_sign (i : Fin 4) : vector i = -1 ∨ vector i = 1 := by
  fin_cases i <;> norm_num [vector]

private theorem signed_prefixes (π : Equiv.Perm (Fin 4)) :
    ∃ ε : Fin 4 → ℝ, (∀ i, ε i = -1 ∨ ε i = 1) ∧
      ∀ k : ℕ, k ≤ 4 →
        ‖∑ i ∈ Finset.univ.filter (fun i : Fin 4 => i.val < k), ε i • vector (π i)‖ ≤ 1 := by
  let ε : Fin 4 → ℝ := fun i => if i.val % 2 = 0 then vector (π i) else -vector (π i)
  refine ⟨ε, ?_, ?_⟩
  · intro i
    dsimp [ε]
    split <;> rcases vector_sign (π i) with h | h <;> simp [h]
  · intro k hk
    have hterm : ∀ i : Fin 4, ε i • vector (π i) = if i.val % 2 = 0 then 1 else -1 := by
      intro i
      rcases vector_sign (π i) with h | h <;>
        by_cases hi : i.val % 2 = 0 <;> simp [ε, h, hi]
    simp_rw [hterm]
    interval_cases k <;> rw [← List.sum_take_ofFn] <;> norm_num [List.ofFn_succ]

private theorem total_sum : ∑ i, vector i = 0 := by
  norm_num [Fin.sum_univ_succ, vector]

private theorem identity_prefix_exceeds_bound :
    ‖∑ i ∈ Finset.univ.filter (fun i : Fin 4 => i.val < 2), vector i‖ > 1 := by
  rw [← List.sum_take_ofFn]
  norm_num [List.ofFn_succ, vector]

private theorem exists_bounded_ordering :
    ∃ σ : Equiv.Perm (Fin 4), σ ≠ Equiv.refl (Fin 4) ∧ ∀ k : ℕ, k ≤ 4 →
      ‖∑ i ∈ Finset.univ.filter (fun i : Fin 4 => i.val < k), vector (σ i)‖ ≤ 1 := by
  obtain ⟨σ, hσ⟩ :=
    MathlibExt.Geometry.SignedPrefixesWanted.exists_ordering_of_signed_prefixes
      ℝ 4 (by norm_num) vector total_sum 1 (by norm_num) signed_prefixes
  refine ⟨σ, ?_, hσ⟩
  intro h
  have hb := hσ 2 (by norm_num)
  rw [h] at hb
  exact (not_le_of_gt identity_prefix_exceeds_bound) (by simpa using hb)

end MathlibExtTest.Geometry.SignedPrefixes
