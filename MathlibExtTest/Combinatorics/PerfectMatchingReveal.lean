/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PerfectMatchingReveal

open MathlibExt.Combinatorics.PerfectMatching

-- The identity is the perfect matching of the empty set.
example : (1 : Equiv.Perm (Fin 3)) ∈ matchingsOn (∅ : Finset (Fin 3)) :=
  mem_matchingsOn.mpr ⟨by simp, by simp⟩

-- The transposition of `0` and `1` is a perfect matching of `{0, 1}`.
example : Equiv.swap (0 : Fin 3) 1 ∈ matchingsOn ({0, 1} : Finset (Fin 3)) := by
  refine mem_matchingsOn.mpr ⟨?_, ?_⟩ <;> decide

-- Counting the partners of `0` in `{0, 1, 2, 3}`: three matchings of four points.
example : (matchingsOn (Finset.univ : Finset (Fin 4))).card =
    3 * (matchingsOn (erase₂ (Finset.univ : Finset (Fin 4)) 0 1)).card := by
  rw [card_matchingsOn_eq_mul (Finset.mem_univ 0) (Finset.mem_univ 1) (by decide)]
  simp

-- Revealing the partner of `0` in `{0, 1, 2, 3}`, with `g τ` the partner of `0`: the three perfect
-- matchings pair `0` with `1`, `2` and `3`, and each side of the identity is `1 + 2 + 3 = 6`.
example :
    ∑ τ ∈ matchingsOn (Finset.univ : Finset (Fin 4)), ((τ 0 : Fin 4) : ℕ) = 6 ∧
      ∑ h' ∈ (Finset.univ : Finset (Fin 4)).erase 0,
        ∑ τ' ∈ matchingsOn (erase₂ (Finset.univ : Finset (Fin 4)) 0 h'),
          (((τ' * Equiv.swap 0 h') 0 : Fin 4) : ℕ) = 6 ∧
      ∑ τ ∈ matchingsOn (Finset.univ : Finset (Fin 4)), ((τ 0 : Fin 4) : ℕ) =
        ∑ h' ∈ (Finset.univ : Finset (Fin 4)).erase 0,
          ∑ τ' ∈ matchingsOn (erase₂ (Finset.univ : Finset (Fin 4)) 0 h'),
            (((τ' * Equiv.swap 0 h') 0 : Fin 4) : ℕ) :=
  ⟨by decide, by decide, sum_matchingsOn_eq (Finset.mem_univ 0) _⟩
