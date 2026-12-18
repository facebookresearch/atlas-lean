/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumStringAttractorDefs

/-!
# Lower bounds on string attractors

A string attractor of a nonempty string has at least one position and at least as many positions
as the string has distinct letters: the one-letter substring `T[i..i]` must have an occurrence
`T[i'..j']` that contains a position of the attractor, and an occurrence of a one-letter substring
is a single position, which then carries the letter `T[i]`. Distinct letters are carried by
distinct positions.

Source: D. Kempa and N. Prezza, *At the Roots of Dictionary Compression: String Attractors*,
STOC 2018, pp. 827–840, doi:10.1145/3188745.3188814, Definition 3.1 and Examples 3.2–3.3;
arXiv:1710.10964v4.
-/

@[expose] public section

namespace WantedExt.ComputerScience.StringAttractors

open MetaMathlibExt.Complexity.NPComplete.MinimumStringAttractor

/-- The substring `T[i..i]` is the one-letter list `[T[i]]`. -/
theorem substring_self {T : List ℕ} {i : ℕ} (hi : i < T.length) :
    substring T i i = [T[i]] := by
  rw [substring, Nat.add_sub_cancel_left, List.drop_eq_getElem_cons hi]
  rfl

/-- For `i ≤ j < |T|`, the substring `T[i..j]` has length `j + 1 - i`. -/
theorem length_substring {T : List ℕ} {i j : ℕ} (hj : j < T.length) :
    (substring T i j).length = j + 1 - i := by
  rw [substring, List.length_take, List.length_drop]
  omega

/-- Every letter of `T` is the letter of `T` at some position of a string attractor of `T`. -/
theorem exists_mem_getElem_eq_of_isStringAttractor {T : List ℕ} {Γ : Finset ℕ}
    (hΓ : IsStringAttractor T Γ) {a : ℕ} (ha : a ∈ T) :
    ∃ x ∈ Γ, ∃ hx : x < T.length, T[x] = a := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨i', j', hij', hj', heq, x, hx, hix, hxj⟩ := hΓ.2 i i le_rfl hi
  have hlen := congrArg List.length heq
  rw [length_substring hj', length_substring hi] at hlen
  have hj : j' = i' := by omega
  subst hj
  have hx' : x = j' := by omega
  subst hx'
  rw [substring_self hj', substring_self hi] at heq
  exact ⟨x, hx, hj', (List.cons.inj heq).1⟩

/-- **Lower bounds on string attractors.** Every string attractor `Γ` of a nonempty string `T`
(`IsStringAttractor`, Kempa and Prezza, Definition 3.1, with natural-number letters and zero-based
positions) has at least one position and at least as many positions as `T` has distinct letters.

Source: D. Kempa and N. Prezza, *At the Roots of Dictionary Compression: String Attractors*,
STOC 2018, pp. 827–840, doi:10.1145/3188745.3188814, Definition 3.1 and Examples 3.2–3.3;
arXiv:1710.10964v4. -/
theorem card_le_card_of_isStringAttractor (T : List ℕ) (_hT : 1 ≤ T.length)
    (Γ : Finset ℕ) (_hΓ : IsStringAttractor T Γ) :
    1 ≤ Γ.card ∧ T.toFinset.card ≤ Γ.card := by
  have hsub : T.toFinset ⊆ Γ.image fun x => T.getD x 0 := by
    intro a ha
    obtain ⟨x, hx, hxl, hxa⟩ :=
      exists_mem_getElem_eq_of_isStringAttractor _hΓ (List.mem_toFinset.mp ha)
    exact Finset.mem_image.mpr ⟨x, hx, by rw [List.getD_eq_getElem _ _ hxl, hxa]⟩
  have hcard : T.toFinset.card ≤ Γ.card := (Finset.card_le_card hsub).trans Finset.card_image_le
  refine ⟨?_, hcard⟩
  have hne : T.toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos (by omega : 0 < T.length)
    exact ⟨a, List.mem_toFinset.mpr ha⟩
  exact hne.card_pos.trans_le hcard

end WantedExt.ComputerScience.StringAttractors
