/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FastVanDerWaerdenGameMakerWinsWithinOfTree

/-!
# Tests for the tree criterion for fast wins

Applies the tree criterion to a three-move tree for `{0, 1}` with a single
root child and a binary split below it.

Hannah Alpert, Liam Barham, Brian Freidin, Ian Tan, and Alexandra Weiner,
"Fast Winning Strategies in a Generalized van der Waerden Game",
*INTEGERS* 26 (2026), Article A40 (arXiv:2309.11367), Proposition 1.
-/

namespace MathlibExtTest.Combinatorics.FastVanDerWaerdenGameMakerWinsWithinOfTree

open Finset

example : MetaMathlibExt.FastVanDerWaerdenGame.MakerWinsWithin {0, 1} 3 ∅ ∅ := by
  apply MetaMathlibExt.FastVanDerWaerdenGame.makerWinsWithin_of_tree
    {0, 1} 3 (0 : ℚ) {[(0 : ℚ)], [(0 : ℚ), 1], [(0 : ℚ), 1, 2], [(0 : ℚ), 1, 3]}
  · decide
  · decide
  · intro l hl l' hpre hne
    simp only [mem_insert, mem_singleton] at hl
    cases hl with
    | inl h0 =>
      subst h0
      have heq := List.prefix_iff_eq_take.mp hpre
      have hlen : l'.length ≤ 1 := by
        have hle := hpre.length_le
        simpa using hle
      have hlenNe : l'.length ≠ 0 := by
        intro he
        exact hne (List.length_eq_zero_iff.mp he)
      have h1 : l'.length = 1 := by omega
      rw [heq, h1]
      decide
    | inr h1 =>
      cases h1 with
      | inl h01 =>
        subst h01
        have heq := List.prefix_iff_eq_take.mp hpre
        have hlen : l'.length ≤ 2 := by
          have hle := hpre.length_le
          simpa using hle
        have hlenNe : l'.length ≠ 0 := by
          intro he
          exact hne (List.length_eq_zero_iff.mp he)
        have h12 : l'.length = 1 ∨ l'.length = 2 := by omega
        cases h12 with
        | inl h1 =>
          rw [heq, h1]
          decide
        | inr h2 =>
          rw [heq, h2]
          decide
      | inr h2 =>
        cases h2 with
        | inl h012 =>
          subst h012
          have heq := List.prefix_iff_eq_take.mp hpre
          have hlen : l'.length ≤ 3 := by
            have hle := hpre.length_le
            simpa using hle
          have hlenNe : l'.length ≠ 0 := by
            intro he
            exact hne (List.length_eq_zero_iff.mp he)
          have h123 : l'.length = 1 ∨ l'.length = 2 ∨ l'.length = 3 := by omega
          cases h123 with
          | inl h1 =>
            rw [heq, h1]
            decide
          | inr h23 =>
            cases h23 with
            | inl h2 =>
              rw [heq, h2]
              decide
            | inr h3 =>
              rw [heq, h3]
              decide
        | inr h013 =>
          subst h013
          have heq := List.prefix_iff_eq_take.mp hpre
          have hlen : l'.length ≤ 3 := by
            have hle := hpre.length_le
            simpa using hle
          have hlenNe : l'.length ≠ 0 := by
            intro he
            exact hne (List.length_eq_zero_iff.mp he)
          have h123 : l'.length = 1 ∨ l'.length = 2 ∨ l'.length = 3 := by omega
          cases h123 with
          | inl h1 =>
            rw [heq, h1]
            decide
          | inr h23 =>
            cases h23 with
            | inl h2 =>
              rw [heq, h2]
              decide
            | inr h3 =>
              rw [heq, h3]
              decide
  · decide
  · constructor
    · decide
    · exact ⟨[(0 : ℚ), 1, 2], by decide, rfl⟩
  · intro l hl hleaf
    simp only [mem_insert, mem_singleton] at hl
    cases hl with
    | inl h0 =>
      subst h0
      have hcon := hleaf 1
      have hmem : ([(0 : ℚ)] ++ [1]) ∈ ({[(0 : ℚ)], [(0 : ℚ), 1],
        [(0 : ℚ), 1, 2], [(0 : ℚ), 1, 3]} : Finset (List ℚ)) := by decide
      exact (hcon hmem).elim
    | inr h1 =>
      cases h1 with
      | inl h01 =>
        subst h01
        have hcon := hleaf 2
        have hmem : ([(0 : ℚ), 1] ++ [2]) ∈ ({[(0 : ℚ)], [(0 : ℚ), 1],
          [(0 : ℚ), 1, 2], [(0 : ℚ), 1, 3]} : Finset (List ℚ)) := by decide
        exact (hcon hmem).elim
      | inr h2 =>
        cases h2 with
        | inl h012 =>
          subst h012
          refine ⟨{(0 : ℚ), 1}, by decide, 1, 0, one_pos, by simp⟩
        | inr h013 =>
          subst h013
          refine ⟨{(0 : ℚ), 1}, by decide, 1, 0, one_pos, by simp⟩
  · intro l hl hne hex
    simp only [mem_insert, mem_singleton] at hl
    cases hl with
    | inl h0 =>
      subst h0
      simp at hne
    | inr h1 =>
      cases h1 with
      | inl h01 =>
        subst h01
        decide
      | inr h2 =>
        cases h2 with
        | inl h012 =>
          subst h012
          obtain ⟨x, hx⟩ := hex
          simp only [mem_insert, mem_singleton] at hx
          cases hx with
          | inl heq =>
            have hlen := congrArg List.length heq
            simp only [List.length_append, List.length_cons,
              List.length_nil] at hlen
            omega
          | inr hx1 =>
            cases hx1 with
            | inl heq =>
              have hlen := congrArg List.length heq
              simp only [List.length_append, List.length_cons,
                List.length_nil] at hlen
              omega
            | inr hx2 =>
              cases hx2 with
              | inl heq =>
                have hlen := congrArg List.length heq
                simp only [List.length_append, List.length_cons,
                  List.length_nil] at hlen
                omega
              | inr hx3 =>
                have hlen := congrArg List.length hx3
                simp only [List.length_append, List.length_cons,
                  List.length_nil] at hlen
                omega
        | inr h013 =>
          subst h013
          obtain ⟨x, hx⟩ := hex
          simp only [mem_insert, mem_singleton] at hx
          cases hx with
          | inl heq =>
            have hlen := congrArg List.length heq
            simp only [List.length_append, List.length_cons,
              List.length_nil] at hlen
            omega
          | inr hx1 =>
            cases hx1 with
            | inl heq =>
              have hlen := congrArg List.length heq
              simp only [List.length_append, List.length_cons,
                List.length_nil] at hlen
              omega
            | inr hx2 =>
              cases hx2 with
              | inl heq =>
                have hlen := congrArg List.length heq
                simp only [List.length_append, List.length_cons,
                  List.length_nil] at hlen
                omega
              | inr hx3 =>
                have hlen := congrArg List.length hx3
                simp only [List.length_append, List.length_cons,
                  List.length_nil] at hlen
                omega

end MathlibExtTest.Combinatorics.FastVanDerWaerdenGameMakerWinsWithinOfTree
