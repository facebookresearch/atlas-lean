/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logic.AssociativeNormalModalLogicIsAssociativeNormalIff
import Mathlib.Algebra.Group.Nat.Defs

/-!
# Tests for normal extensions of the least associative modal logic

Use both directions of the characterization to derive substitution consequences.
A multiplication model realizes a binary diamond at two distinct positive factors and
refutes an atom. Adjoining one atom to `AK₂` preserves containment but violates normality,
showing why normality is required.

Source: S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics*, The Journal of Symbolic Logic (2026), pp. 1–26,
https://doi.org/10.1017/jsl.2026.10256; Definition 2.1 (a normal modal logic is associative if it
contains the associativity axiom, that is, if it contains `AK₂`), numbered as in
https://arxiv.org/abs/2506.16366v2.
-/

namespace CSLibExtTest.Logic.AssociativeNormalModalLogicIsAssociativeNormalIff

open AssociativeModalLogic AssociativeModalLogic.Wanted
open Cslib.Logic.Modal (Model Satisfies)

example (L : Set (Formula ℕ)) (hL : IsAssociativeNormal L) (σ : ℕ → Formula ℕ)
    (φ : Formula ℕ) (hφ : AK2.{0, 0} φ) : substitute σ φ ∈ L := by
  obtain ⟨hNormal, hAK2⟩ := (isAssociativeNormal_iff L).mp hL
  obtain ⟨_, _, _, _, _, _, hSub, _, _⟩ := hNormal
  exact hSub σ φ (hAK2 hφ)

example (L : Set (Formula ℕ)) (hNormal : IsNormal L) (hAK2 : {φ | AK2.{0, 0} φ} ⊆ L)
    (σ : ℕ → Formula ℕ) : substitute σ associativityAxiom ∈ L := by
  have hAssoc := ((isAssociativeNormal_iff L).mpr ⟨hNormal, hAK2⟩).2
  obtain ⟨_, _, _, _, _, _, hSub, _, _⟩ := hNormal
  exact hSub σ associativityAxiom hAssoc

private def multiplicationModel : Model ℕ signature ℕ where
  toFrame := Frame.ofSemigroup ℕ
  v x n := x = n + 2

example : Satisfies multiplicationModel 6 (binaryDiamond (.atom 0) (.atom 1)) := by
  rw [satisfies_binaryDiamond]
  exact ⟨2, 3, rfl, rfl, rfl⟩

example :
    {φ | AK2.{0, 0} φ} ⊆ {φ | AK2.{0, 0} φ} ∪ {(.atom 0 : Formula ℕ)} ∧
      ¬ IsAssociativeNormal ({φ | AK2.{0, 0} φ} ∪ {(.atom 0 : Formula ℕ)}) := by
  refine ⟨Set.subset_union_left, ?_⟩
  intro hL
  obtain ⟨hNormal, _⟩ := (isAssociativeNormal_iff _).mp hL
  obtain ⟨_, _, _, _, _, _, hSub, _, _⟩ := hNormal
  have hAtom := hSub (fun _ => .atom 1) (.atom 0) (Or.inr rfl)
  change AK2.{0, 0} (.atom 1) ∨ (.atom 1 : Formula ℕ) = .atom 0 at hAtom
  rcases hAtom with h | h
  · have hs := h ℕ (Frame.ofSemigroup ℕ) (Frame.ofSemigroup_isAssociative ℕ)
      multiplicationModel rfl 2
    change 2 = 3 at hs
    contradiction
  · cases h

end CSLibExtTest.Logic.AssociativeNormalModalLogicIsAssociativeNormalIff
