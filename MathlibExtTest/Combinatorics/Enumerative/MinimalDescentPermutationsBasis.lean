/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.MinimalDescentPermutationsAddTwo
import MathlibExt.Combinatorics.Enumerative.MinimalDescentPermutationsLadder
import Mathlib.Data.Fintype.Perm

/-!
# Tests for minimal permutations with `d` descents

Examples from M. Bouvel and E. Pergola, *Posets and permutations in the duplication-loss model:
minimal permutations with d descents*, Theoretical Computer Science 411 (2010), 2487–2501,
written with entries numbered from `0`.
-/

open MetaMathlibExt

-- The source's Example 2: `698413725`, here `587302614`, has `4` descents.
example : listDescents [5, 8, 7, 3, 0, 2, 6, 1, 4] = 4 := by decide

-- The permutations `2143` and `3142`, minimal with `2` descents.
local notation "σ2143" => Equiv.ofBijective ![1, 0, 3, 2] (by decide : Function.Bijective
  (![1, 0, 3, 2] : Fin 4 → Fin 4))
local notation "σ3142" => Equiv.ofBijective ![2, 0, 3, 1] (by decide : Function.Bijective
  (![2, 0, 3, 1] : Fin 4 → Fin 4))
-- `3214` has `2` descents but contains `321`.
local notation "σ3214" => Equiv.ofBijective ![2, 1, 0, 3] (by decide : Function.Bijective
  (![2, 1, 0, 3] : Fin 4 → Fin 4))

example : IsMinimalWithDescents 2 σ2143 :=
  (isMinimalWithDescents_iff_eraseIdx _).2 (by decide +kernel)

example : IsMinimalWithDescents 2 σ3142 :=
  (isMinimalWithDescents_iff_eraseIdx _).2 (by decide +kernel)

example : ¬ IsMinimalWithDescents 2 σ3214 := fun h =>
  absurd ((isMinimalWithDescents_iff_eraseIdx _).1 h) (by decide +kernel)

-- The source's Example 4: `642197385` is minimal with `6` descents, while `8 6 1 3 2 4 11 9 5 10 7`
-- has `6` descents and is not minimal.
example : IsMinimalWithDescents 6 (Equiv.ofBijective ![5, 3, 1, 0, 8, 6, 2, 7, 4]
    (by decide : Function.Bijective (![5, 3, 1, 0, 8, 6, 2, 7, 4] : Fin 9 → Fin 9))) :=
  (isMinimalWithDescents_iff_eraseIdx _).2 (by decide +kernel)

example : ¬ IsMinimalWithDescents 6 (Equiv.ofBijective ![7, 5, 0, 2, 1, 3, 10, 8, 4, 9, 6]
    (by decide : Function.Bijective (![7, 5, 0, 2, 1, 3, 10, 8, 4, 9, 6] : Fin 11 → Fin 11))) :=
  fun h => absurd ((isMinimalWithDescents_iff_eraseIdx _).1 h) (by decide +kernel)

-- A pattern has at most as many descents as the permutation: `21` occurs in `2143`.
example : permDescents (Equiv.swap (0 : Fin 2) 1) ≤ permDescents σ2143 :=
  permDescents_le_of_hasPattern ⟨![0, 1], by decide, by decide⟩

-- The counts of the extreme sizes for `d = 2` and `d = 3`, checked by enumeration: two minimal
-- permutations with `2` descents of size `4` (`catalan 2 = 2 = 2 ^ 4 - 3 * 4 - 2`) and ten with
-- `3` descents of size `5` (`2 ^ 5 - 4 * 5 - 2 = 10`).
example : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => listDescents (List.ofFn σ) = 2 ∧
    ∀ j : Fin 4, listDescents ((List.ofFn σ).eraseIdx j) < 2).card = 2 := by
  decide +kernel

example : (Finset.univ.filter fun σ : Equiv.Perm (Fin 5) => listDescents (List.ofFn σ) = 3 ∧
    ∀ j : Fin 5, listDescents ((List.ofFn σ).eraseIdx j) < 3).card = 10 := by
  decide +kernel

example : Nat.card {σ : Equiv.Perm (Fin (2 * 2)) // IsMinimalWithDescents 2 σ} = 2 := by
  rw [natCard_isMinimalWithDescents_two_mul, catalan_two]

example : Nat.card {σ : Equiv.Perm (Fin (3 + 2)) // IsMinimalWithDescents 3 σ} = 10 := by
  have := natCard_isMinimalWithDescents_add_two 3
  omega

-- The non-interval subsets of a set of four elements, `{1, 3}`, `{1, 4}`, `{2, 4}`, `{1, 2, 4}`
-- and `{1, 3, 4}` in the source's numbering, are five.
example : (Finset.univ.filter fun s : Finset (Fin 4) => IsNonInterval s).card = 5 := by
  have := card_nonInterval 4
  omega
