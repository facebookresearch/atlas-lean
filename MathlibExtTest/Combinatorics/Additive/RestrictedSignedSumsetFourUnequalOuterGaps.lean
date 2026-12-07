/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetFourUnequalOuterGaps
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

open MetaMathlibExt

private def sign (i : Fin 3) : ℤ := (i.val : ℤ) - 1

-- Enumerate all sign assignments rather than using the proof's selected rows.
private def enumeratedSums (A : Finset ℤ) : Finset ℤ :=
  (Finset.univ.filter fun c : (↥A → Fin 3) => ∑ x, |sign (c x)| = 4).image
    (fun c => ∑ x : ↥A, sign (c x) * x.val)

private theorem enumeratedSums_subset (A : Finset ℤ) :
    enumeratedSums A ⊆ restrictedSignedSumset 4 A := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
  have hcard := (Finset.mem_filter.mp hc).2
  let w (z : ℤ) := if hz : z ∈ A then sign (c ⟨z, hz⟩) else 0
  have hw (i : ↥A) : w i.val = sign (c i) := by simp [w, i.property]
  have huniv : A.attach = (Finset.univ : Finset ↥A) := Finset.attach_eq_univ
  refine (mem_restrictedSignedSumset_iff _ _ _).mpr ⟨w, ?_, ?_, ?_⟩
  · intro z hz
    rw [hw ⟨z, hz⟩]
    have hs : ∀ i, sign i = -1 ∨ sign i = 0 ∨ sign i = 1 := by decide
    exact hs _
  · rw [← Finset.sum_attach A (fun z => |w z|), huniv]
    change ∑ i : ↥A, |w i.val| = (4 : ℤ)
    simpa only [hw] using hcard
  · rw [← Finset.sum_attach A (fun z => w z * z), huniv]
    simp only [hw]

private theorem bound_from_enumeration {A : Finset ℤ} (h : 26 ≤ (enumeratedSums A).card) :
    26 ≤ (restrictedSignedSumset 4 A).card :=
  h.trans (Finset.card_le_card (enumeratedSums_subset A))

-- Cases A(i), A(ii), A(iii), respectively.
example : 26 ≤ (restrictedSignedSumset 4 {2, 3, 4, 6, 7}).card :=
  bound_from_enumeration (by decide +kernel)

example : 26 ≤ (restrictedSignedSumset 4 {2, 3, 4, 6, 8}).card :=
  bound_from_enumeration (by decide +kernel)

example : 26 ≤ (restrictedSignedSumset 4 {2, 3, 4, 7, 8}).card :=
  bound_from_enumeration (by decide +kernel)

-- Cases B(i), B(ii), B(iii), B(iv), respectively.
example : 26 ≤ (restrictedSignedSumset 4 {1, 2, 3, 6, 7}).card :=
  bound_from_enumeration (by decide +kernel)

example : 26 ≤ (restrictedSignedSumset 4 {1, 4, 5, 6, 7}).card :=
  bound_from_enumeration (by decide +kernel)

example : 26 ≤ (restrictedSignedSumset 4 {2, 3, 5, 7, 8}).card :=
  bound_from_enumeration (by decide +kernel)

example : 26 ≤ (restrictedSignedSumset 4 {2, 3, 5, 7, 15}).card :=
  bound_from_enumeration (by decide +kernel)

-- A client of the theorem in the last collision case.
example : ((restrictedSignedSumset 4 (orderedFinset ![2, 3, 5, 7, 15])).card : ℤ) ≥ 26 := by
  refine card_restrictedSignedSumset_four_ge_of_unequal_outer_gaps _ ?_ (by decide)
    (by decide) (by decide)
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | contradiction | decide
