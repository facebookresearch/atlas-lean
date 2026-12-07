/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Fin.Basic
import MathlibExt.Combinatorics.Additive.RestrictedSignedSumset
import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetFourEqualOuterSumEq
import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetWitnessCount

namespace MetaMathlibExt

private def coefficient (i : Fin 3) : ℤ := (i.val : ℤ) - 1

-- Exhaust all ternary coefficient choices rather than using the proof's witness lists.
private def fourFold (a : Fin 5 → ℤ) : Finset ℤ :=
  ((Finset.univ : Finset (Fin 5 → Fin 3)).filter fun c => ∑ i, |coefficient (c i)| = 4).image
    fun c => ∑ i, coefficient (c i) * a i

private theorem fourFold_subset {a : Fin 5 → ℤ} (ha : Function.Injective a) :
    fourFold a ⊆ restrictedSignedSumset 4 (orderedFinset a) := by
  intro z hz
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
  exact mem_restrictedSignedSumset_of_fin_coefficients (n := 5) ha (coefficient ∘ c)
    (fun i => (show ∀ j : Fin 3, coefficient j = -1 ∨ coefficient j = 0 ∨ coefficient j = 1
      from by decide) (c i)) (Finset.mem_filter.mp hc).2

-- The middle gap is 1, below twice the least element.
example : (29 : ℤ) ≤ (restrictedSignedSumset 4 (orderedFinset ![1, 2, 3, 4, 5])).card := by
  have ha : StrictMono (![1, 2, 3, 4, 5] : Fin 5 → ℤ) := Fin.strictMono_iff_lt_succ.mpr (by decide)
  have hcard : (fourFold ![1, 2, 3, 4, 5]).card = 29 := by decide +kernel
  have h := Finset.card_le_card (fourFold_subset ha.injective)
  rw [hcard] at h
  exact_mod_cast h

-- The middle gap is 3, above twice the least element.
example : (39 : ℤ) ≤ (restrictedSignedSumset 4 (orderedFinset ![1, 2, 5, 6, 7])).card := by
  have ha : StrictMono (![1, 2, 5, 6, 7] : Fin 5 → ℤ) := Fin.strictMono_iff_lt_succ.mpr (by decide)
  have hcard : (fourFold ![1, 2, 5, 6, 7]).card = 39 := by decide +kernel
  have h := Finset.card_le_card (fourFold_subset ha.injective)
  rw [hcard] at h
  exact_mod_cast h

example : (26 : ℤ) ≤ (restrictedSignedSumset 4 (orderedFinset ![1, 2, 3, 4, 5])).card :=
  card_restrictedSignedSumset_four_ge_of_equal_outer_gaps_eq ![1, 2, 3, 4, 5]
    (Fin.strictMono_iff_lt_succ.mpr (by decide)) (by decide) (by decide) (by decide) (by decide)

example : (26 : ℤ) ≤ (restrictedSignedSumset 4 (orderedFinset ![1, 2, 5, 6, 7])).card :=
  card_restrictedSignedSumset_four_ge_of_equal_outer_gaps_eq ![1, 2, 5, 6, 7]
    (Fin.strictMono_iff_lt_succ.mpr (by decide)) (by decide) (by decide) (by decide) (by decide)

-- Unequal first and third gaps: the ternary coefficient enumeration gives 37 values.
example : (37 : ℤ) ≤ (restrictedSignedSumset 4 (orderedFinset ![1, 2, 3, 6, 7])).card := by
  have ha : StrictMono (![1, 2, 3, 6, 7] : Fin 5 → ℤ) := Fin.strictMono_iff_lt_succ.mpr (by decide)
  have hcard : (fourFold ![1, 2, 3, 6, 7]).card = 37 := by decide +kernel
  have h := Finset.card_le_card (fourFold_subset ha.injective)
  rw [hcard] at h
  exact_mod_cast h

-- Equal outer gaps and an exceptional final gap: check the count on a doubled tuple.
example : (33 : ℤ) ≤ (restrictedSignedSumset 4 (orderedFinset ![2, 4, 6, 8, 14])).card := by
  have ha : StrictMono (![2, 4, 6, 8, 14] : Fin 5 → ℤ) := Fin.strictMono_iff_lt_succ.mpr (by decide)
  have hcard : (fourFold ![2, 4, 6, 8, 14]).card = 33 := by decide +kernel
  have h := Finset.card_le_card (fourFold_subset ha.injective)
  rw [hcard] at h
  exact_mod_cast h

-- Both collisions in the second equal-gap case occur on this scaled tuple.
example : (37 : ℤ) ≤ (restrictedSignedSumset 4 (orderedFinset ![4, 6, 8, 10, 14])).card := by
  have ha : StrictMono (![4, 6, 8, 10, 14] : Fin 5 → ℤ) :=
    Fin.strictMono_iff_lt_succ.mpr (by decide)
  have hcard : (fourFold ![4, 6, 8, 10, 14]).card = 37 := by decide +kernel
  have h := Finset.card_le_card (fourFold_subset ha.injective)
  rw [hcard] at h
  exact_mod_cast h

example : (26 : ℤ) ≤ (restrictedSignedSumset 4 (orderedFinset ![1, 2, 3, 6, 7])).card :=
  card_restrictedSignedSumset_four_ge_of_no_regular_gap ![1, 2, 3, 6, 7]
    (Fin.strictMono_iff_lt_succ.mpr (by decide)) (by decide) (by decide)

example : (26 : ℤ) ≤ (restrictedSignedSumset 4 (orderedFinset ![1, 2, 3, 4, 5])).card :=
  card_restrictedSignedSumset_four_ge_of_no_regular_gap ![1, 2, 3, 4, 5]
    (Fin.strictMono_iff_lt_succ.mpr (by decide)) (by decide) (by decide)

example : (26 : ℤ) ≤ (restrictedSignedSumset 4 (orderedFinset ![2, 4, 6, 8, 14])).card :=
  card_restrictedSignedSumset_four_ge_of_no_regular_gap ![2, 4, 6, 8, 14]
    (Fin.strictMono_iff_lt_succ.mpr (by decide)) (by decide) (by decide)

example : (26 : ℤ) ≤ (restrictedSignedSumset 4 (orderedFinset ![4, 6, 8, 10, 14])).card :=
  card_restrictedSignedSumset_four_ge_of_no_regular_gap ![4, 6, 8, 10, 14]
    (Fin.strictMono_iff_lt_succ.mpr (by decide)) (by decide) (by decide)

example : (26 : ℤ) ≤ (restrictedSignedSumset 4 (orderedFinset ![4, 6, 8, 10, 14])).card :=
  card_restrictedSignedSumset_four_ge_of_equal_outer_gaps_ne ![4, 6, 8, 10, 14]
    (Fin.strictMono_iff_lt_succ.mpr (by decide)) (by decide) (by decide) (by decide) (by decide)

end MetaMathlibExt
