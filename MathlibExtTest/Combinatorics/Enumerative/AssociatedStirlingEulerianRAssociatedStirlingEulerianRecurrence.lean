/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRAssociatedStirlingEulerianRecurrence

/-!
# Tests for the recurrence for the $r$-associated Stirling Eulerian numbers

For $r = 0$ every permutation counts, the only circular permutation of one point has no
excedance, and the recurrence becomes the classical recurrence
$A^0_{n,m} = (m+1) A^0_{n-1,m} + (n-m) A^0_{n-1,m-1}$ for permutations counted by excedances.
The count of permutations whose largest point lies in a cycle of length $j + 1$ is checked on
the permutations of one point.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 30.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianRecurrence

open MetaMathlibExt

-- The circular permutation of one point is the identity, which has no excedance.
private theorem circularEulerian_one (s : ℕ) : circularEulerian 1 s = if s = 0 then 1 else 0 := by
  have h1 : ∀ σ : Equiv.Perm (Fin 1), excedanceCount 1 σ = 0 := by
    intro σ
    rw [Subsingleton.elim σ 1]
    decide
  have h2 : ∀ σ : Equiv.Perm (Fin 1), (0 < 1 ∧ ∀ i j : Fin 1, σ.SameCycle i j) := by
    intro σ
    refine ⟨Nat.one_pos, fun i j => ?_⟩
    rw [Subsingleton.elim i j]
  unfold circularEulerian
  split_ifs with hs
  · subst hs
    simp [h1, h2]
  · simp [h1, h2, Ne.symm hs]

-- For `r = 0` the recurrence is the classical recurrence for permutations by excedances.
example (n m : ℕ) (hm : m ≤ n) (hn : 1 ≤ n) :
    rAssociatedStirlingEulerian 0 n m =
      (m + 1) * rAssociatedStirlingEulerian 0 (n - 1) m +
        (if m = 0 then 0 else (n - m) * rAssociatedStirlingEulerian 0 (n - 1) (m - 1)) := by
  rw [rAssociatedStirlingEulerian_recurrence 0 n m hm (by omega), Nat.choose_zero_right,
    one_mul, Finset.sum_eq_single 0 (fun s _ hs => by simp [circularEulerian_one, hs])
      (fun h => absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h)]
  simp only [zero_add, circularEulerian_one, ↓reduceIte, Nat.sub_zero]
  ring

-- The single permutation of one point has its largest point in a cycle of one point.
example : ((Finset.univ.filter (IsRAssociatedCyclePerm 0 1)).filter (fun σ =>
      excedanceCount 1 σ = 0 ∧
        (Finset.univ.filter fun x => σ.SameCycle (Fin.last 0) x).card = 0 + 1)).card =
    Nat.choose 0 0 * ∑ i ∈ Finset.range 1,
      circularEulerian 1 i * rAssociatedStirlingEulerian 0 0 (0 - i) :=
  card_rAssociated_lastCycle_card 0 0 0 0 le_rfl

end MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianRecurrence
