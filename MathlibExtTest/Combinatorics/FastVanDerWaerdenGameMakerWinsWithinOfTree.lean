/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FastVanDerWaerdenGameMakerWinsWithinOfTree
import Mathlib.Tactic.NormNum

/-!
# Tests for the tree criterion for fast wins

Applies the tree criterion to a three-move tree for `{0, 1}` with a single
root child and a binary split below it, and to a three-move tree for
`{0, 1, 2}` with rational root-to-vertex paths `[0]`, `[0, 2]`, `[0, 2, 1]`,
`[0, 2, 4]`. The second tree has a one-child root and a binary split below
the internal node; its leaves carry the positive affine copies with
`(scale, offset) = (1, 0)` and `(2, 0)`, and the two-point stem carries none.

Hannah Alpert, Liam Barham, Brian Freidin, Ian Tan, and Alexandra Weiner,
"Fast Winning Strategies in a Generalized van der Waerden Game",
*INTEGERS* 26 (2026), Article A40 (arXiv:2309.11367), Proposition 1.
-/

namespace MathlibExtTest.Combinatorics.FastVanDerWaerdenGameMakerWinsWithinOfTree

open Finset

/-- Any nonempty prefix of a list of length at most three is one of its takes. -/
private theorem mem_of_nonempty_prefix {N : Finset (List ℚ)} {l l' : List ℚ}
    (hpre : l' <+: l) (hne : l' ≠ [])
    (hle : l.length ≤ 3)
    (h1 : l.take 1 ∈ N) (h2 : l.take 2 ∈ N) (h3 : l.take 3 ∈ N) :
    l' ∈ N := by
  have heq := List.prefix_iff_eq_take.mp hpre
  have hle' : l'.length ≤ 3 := le_trans hpre.length_le hle
  have hpos : 0 < l'.length :=
    Nat.pos_of_ne_zero fun h => hne (List.length_eq_zero_iff.mp h)
  have hdis : l'.length = 1 ∨ l'.length = 2 ∨ l'.length = 3 := by omega
  cases hdis with
  | inl h =>
    rw [heq, h]
    exact h1
  | inr h =>
    cases h with
    | inl h =>
      rw [heq, h]
      exact h2
    | inr h =>
      rw [heq, h]
      exact h3

/-- A length-three list has no one-element extension in lists of length at most three. -/
private theorem noExt_of_max3 {N : Finset (List ℚ)} {l : List ℚ}
    (hmax : ∀ m ∈ N, m.length ≤ 3) (hl : l.length = 3) :
    ¬ ∃ x, l ++ [x] ∈ N := by
  rintro ⟨x, hx⟩
  have h := hmax _ hx
  have hlen : (l ++ [x]).length = l.length + 1 := by simp
  omega

example : MetaMathlibExt.FastVanDerWaerdenGame.MakerWinsWithin {0, 1} 3 ∅ ∅ := by
  apply MetaMathlibExt.FastVanDerWaerdenGame.makerWinsWithin_of_tree
    {0, 1} 3 (0 : ℚ) {[(0 : ℚ)], [(0 : ℚ), 1], [(0 : ℚ), 1, 2], [(0 : ℚ), 1, 3]}
  · decide
  · decide
  · intro l hl l' hpre hne
    simp only [mem_insert, mem_singleton] at hl
    cases hl with
    | inl h =>
      subst h
      exact mem_of_nonempty_prefix hpre hne (by decide) (by decide) (by decide) (by decide)
    | inr h =>
      cases h with
      | inl h01 =>
        subst h01
        exact mem_of_nonempty_prefix hpre hne (by decide) (by decide) (by decide) (by decide)
      | inr h2 =>
        cases h2 with
        | inl h012 =>
          subst h012
          exact mem_of_nonempty_prefix hpre hne (by decide) (by decide) (by decide) (by decide)
        | inr h013 =>
          subst h013
          exact mem_of_nonempty_prefix hpre hne (by decide) (by decide) (by decide) (by decide)
  · decide
  · constructor
    · decide
    · exact ⟨[(0 : ℚ), 1, 2], by decide, rfl⟩
  · intro l hl hleaf
    simp only [mem_insert, mem_singleton] at hl
    cases hl with
    | inl h =>
      subst h
      exact (hleaf 1 (by decide)).elim
    | inr h =>
      cases h with
      | inl h01 =>
        subst h01
        exact (hleaf 2 (by decide)).elim
      | inr h2 =>
        cases h2 with
        | inl h012 =>
          subst h012
          exact ⟨{(0 : ℚ), 1}, by decide, 1, 0, one_pos, by simp⟩
        | inr h013 =>
          subst h013
          exact ⟨{(0 : ℚ), 1}, by decide, 1, 0, one_pos, by simp⟩
  · intro l hl hne hex
    have hmax : ∀ m ∈ ({[(0 : ℚ)], [(0 : ℚ), 1], [(0 : ℚ), 1, 2],
      [(0 : ℚ), 1, 3]} : Finset (List ℚ)), m.length ≤ 3 := by decide
    simp only [mem_insert, mem_singleton] at hl
    cases hl with
    | inl h =>
      subst h
      exact absurd rfl hne
    | inr h =>
      cases h with
      | inl h01 =>
        subst h01
        decide
      | inr h2 =>
        cases h2 with
        | inl h012 =>
          subst h012
          exact absurd hex (noExt_of_max3 hmax rfl)
        | inr h013 =>
          subst h013
          exact absurd hex (noExt_of_max3 hmax rfl)

example : MetaMathlibExt.FastVanDerWaerdenGame.MakerWinsWithin {0, 1, 2} 3 ∅ ∅ := by
  apply MetaMathlibExt.FastVanDerWaerdenGame.makerWinsWithin_of_tree
    {0, 1, 2} 3 (0 : ℚ) {[(0 : ℚ)], [(0 : ℚ), 2], [(0 : ℚ), 2, 1], [(0 : ℚ), 2, 4]}
  · decide
  · decide
  · intro l hl l' hpre hne
    simp only [mem_insert, mem_singleton] at hl
    cases hl with
    | inl h =>
      subst h
      exact mem_of_nonempty_prefix hpre hne (by decide) (by decide) (by decide) (by decide)
    | inr h =>
      cases h with
      | inl h02 =>
        subst h02
        exact mem_of_nonempty_prefix hpre hne (by decide) (by decide) (by decide) (by decide)
      | inr h2 =>
        cases h2 with
        | inl h021 =>
          subst h021
          exact mem_of_nonempty_prefix hpre hne (by decide) (by decide) (by decide) (by decide)
        | inr h024 =>
          subst h024
          exact mem_of_nonempty_prefix hpre hne (by decide) (by decide) (by decide) (by decide)
  · decide
  · constructor
    · decide
    · exact ⟨[(0 : ℚ), 2, 1], by decide, rfl⟩
  · intro l hl hleaf
    simp only [mem_insert, mem_singleton] at hl
    cases hl with
    | inl h =>
      subst h
      exact (hleaf 2 (by decide)).elim
    | inr h =>
      cases h with
      | inl h02 =>
        subst h02
        exact (hleaf 1 (by decide)).elim
      | inr h2 =>
        cases h2 with
        | inl h021 =>
          subst h021
          exact ⟨{(0 : ℚ), 1, 2}, by decide, 1, 0, one_pos, by simp⟩
        | inr h024 =>
          subst h024
          exact ⟨{(0 : ℚ), 2, 4}, by decide, 2, 0, by decide,
            by simp only [Finset.image_insert, Finset.image_singleton]; norm_num⟩
  · intro l hl hne hex
    have hmax : ∀ m ∈ ({[(0 : ℚ)], [(0 : ℚ), 2], [(0 : ℚ), 2, 1],
      [(0 : ℚ), 2, 4]} : Finset (List ℚ)), m.length ≤ 3 := by decide
    simp only [mem_insert, mem_singleton] at hl
    cases hl with
    | inl h =>
      subst h
      exact absurd rfl hne
    | inr h =>
      cases h with
      | inl h02 =>
        subst h02
        decide
      | inr h2 =>
        cases h2 with
        | inl h021 =>
          subst h021
          exact absurd hex (noExt_of_max3 hmax rfl)
        | inr h024 =>
          subst h024
          exact absurd hex (noExt_of_max3 hmax rfl)

/-- Finite prefix-closure check for the `{0, 1, 2}` tree. -/
example : ∀ l ∈ ({[(0 : ℚ)], [(0 : ℚ), 2], [(0 : ℚ), 2, 1], [(0 : ℚ), 2, 4]} :
    Finset (List ℚ)), l.take 1 ∈ ({[(0 : ℚ)], [(0 : ℚ), 2], [(0 : ℚ), 2, 1],
    [(0 : ℚ), 2, 4]} : Finset (List ℚ)) ∧ l.take 2 ∈ ({[(0 : ℚ)], [(0 : ℚ), 2],
    [(0 : ℚ), 2, 1], [(0 : ℚ), 2, 4]} : Finset (List ℚ)) ∧ l.take 3 ∈
    ({[(0 : ℚ)], [(0 : ℚ), 2], [(0 : ℚ), 2, 1], [(0 : ℚ), 2, 4]} :
    Finset (List ℚ)) := by decide

/-- Four vertices in the `{0, 1, 2}` tree. -/
example : ({[(0 : ℚ)], [(0 : ℚ), 2], [(0 : ℚ), 2, 1], [(0 : ℚ), 2, 4]} :
    Finset (List ℚ)).card = 4 := by decide

/-- Four distinct endpoints in the `{0, 1, 2}` tree. -/
example : (({[(0 : ℚ)], [(0 : ℚ), 2], [(0 : ℚ), 2, 1], [(0 : ℚ), 2, 4]} :
    Finset (List ℚ)).image List.getLast?).card = 4 := by decide

/-- The root has exactly one child. -/
example : (({[(0 : ℚ)], [(0 : ℚ), 2], [(0 : ℚ), 2, 1], [(0 : ℚ), 2, 4]} :
    Finset (List ℚ)).filter fun l' => [(0 : ℚ)] <+: l' ∧ l'.length = 2).card = 1 := by
  decide

/-- The internal non-root node has exactly two children. -/
example : (({[(0 : ℚ)], [(0 : ℚ), 2], [(0 : ℚ), 2, 1], [(0 : ℚ), 2, 4]} :
    Finset (List ℚ)).filter fun l' => [(0 : ℚ), 2] <+: l' ∧ l'.length = 3).card = 2 := by
  decide

/-- Two leaves at maximal length. -/
example : (({[(0 : ℚ)], [(0 : ℚ), 2], [(0 : ℚ), 2, 1], [(0 : ℚ), 2, 4]} :
    Finset (List ℚ)).filter fun l' => l'.length = 3).card = 2 := by decide

/-- Leaf copy with scale one and offset zero. -/
example : ((({0, 1, 2} : Finset ℕ).image fun s : ℕ => (s : ℚ)).image
    fun x : ℚ => 1 * x + 0) = {(0 : ℚ), 1, 2} := by
  simp [Finset.image_insert, Finset.image_singleton]

/-- Leaf copy with scale two and offset zero. -/
example : ((({0, 1, 2} : Finset ℕ).image fun s : ℕ => (s : ℚ)).image
    fun x : ℚ => 2 * x + 0) = {(0 : ℚ), 2, 4} := by
  simp only [Finset.image_insert, Finset.image_singleton]
  norm_num

/-- The two-point stem carries no three-point positive affine copy. -/
example : ¬ ∃ C ⊆ ([(0 : ℚ), 2].toFinset),
    MetaMathlibExt.FastVanDerWaerdenGame.IsRatCopy
      ((({0, 1, 2} : Finset ℕ).image fun s : ℕ => (s : ℚ))) C := by
  rintro ⟨C, hsub, a, b, ha, rfl⟩
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hinj : Function.Injective (fun x : ℚ => a * x + b) := by
    intro x y h
    have h2 : a * x = a * y := add_right_cancel_iff.mp h
    exact mul_left_cancel₀ ha0 h2
  have himg := Finset.card_image_of_injective
    ((({0, 1, 2} : Finset ℕ).image fun s : ℕ => (s : ℚ))) hinj
  have hA : (((( {0, 1, 2} : Finset ℕ).image fun s : ℕ => (s : ℚ)))).card = 3 := by
    decide
  have hS : ([(0 : ℚ), 2].toFinset).card = 2 := by decide
  have hle := Finset.card_le_card hsub
  omega

end MathlibExtTest.Combinatorics.FastVanDerWaerdenGameMakerWinsWithinOfTree
