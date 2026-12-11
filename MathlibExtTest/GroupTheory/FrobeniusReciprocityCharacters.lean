/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FrobeniusReciprocityCharacters

import Mathlib.Data.ZMod.Basic

/-!
# Tests of Frobenius reciprocity for characters

The character inner products are natural numbers, and orthogonality after restriction detects
vanishing of the coinduced intertwining space. A two-dimensional trivial representation of
`C₂ × C₂`, restricted to the kernel of the second projection, gives dimension and inner product
`2` on both sides.
-/

@[expose] public section

namespace MathlibExtTest.GroupTheory.FrobeniusReciprocityCharacters

open MathlibExt.GroupTheory.FrobeniusReciprocityCharactersWanted

universe u v w

/-- Both character inner products are the same natural number, in independent universes. -/
theorem innerProducts_are_natural
    {G : Type u} [Group G] [Fintype G] (S : Subgroup G) [Fintype S]
    {V : Type v} {W : Type w} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ S W)
    [FiniteDimensional ℂ (Representation.coindV S.subtype σ)] :
    ∃ n : ℕ,
      CharacterTheory.charInner (Representation.coind S.subtype σ).character ρ.character = n ∧
      CharacterTheory.charInner σ.character (Representation.character (ρ.comp S.subtype)) = n := by
  have h := frobeniusReciprocity_characters S ρ σ
  exact ⟨CharacterTheory.intertwiningRank ρ (Representation.coind S.subtype σ),
    h.2.1.symm, h.1.symm.trans h.2.1.symm⟩

/-- Orthogonality after restriction is equivalent to a zero coinduced intertwining rank. -/
theorem zeroRank_iff_orthogonal
    {G : Type u} [Group G] [Fintype G] (S : Subgroup G) [Fintype S]
    {V : Type v} {W : Type w} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ S W)
    [FiniteDimensional ℂ (Representation.coindV S.subtype σ)] :
    CharacterTheory.intertwiningRank ρ (Representation.coind S.subtype σ) = 0 ↔
      CharacterTheory.charInner σ.character (Representation.character (ρ.comp S.subtype)) = 0 := by
  have h := frobeniusReciprocity_characters S ρ σ
  rw [h.2.2.2, ← h.2.2.1]
  simp only [Nat.cast_eq_zero]

local notation "C₂" => Multiplicative (ZMod 2)
local notation "G" => C₂ × C₂
local notation "S" => MonoidHom.ker (MonoidHom.snd C₂ C₂)

/-- A proper nontrivial subgroup and a two-dimensional source give multiplicity two. -/
theorem twoDimensional_trivial :
    CharacterTheory.charInner
      (Representation.coind (S).subtype (Representation.trivial ℂ S ℂ)).character
      (Representation.trivial ℂ G (Fin 2 → ℂ)).character = 2 ∧
    CharacterTheory.intertwiningRank (Representation.trivial ℂ G (Fin 2 → ℂ))
      (Representation.coind (S).subtype (Representation.trivial ℂ S ℂ)) = 2 ∧
    CharacterTheory.intertwiningRank
      ((Representation.trivial ℂ G (Fin 2 → ℂ)).comp (S).subtype)
      (Representation.trivial ℂ S ℂ) = 2 := by
  classical
  let : Fintype S := Fintype.ofFinite S
  have h := frobeniusReciprocity_characters S
    (Representation.trivial ℂ G (Fin 2 → ℂ)) (Representation.trivial ℂ S ℂ)
  have hs : CharacterTheory.charInner (Representation.trivial ℂ S ℂ).character
      (Representation.character
        ((Representation.trivial ℂ G (Fin 2 → ℂ)).comp (S).subtype)) = 2 := by
    simp [CharacterTheory.charInner, Representation.character, Representation.trivial, map_ofNat]
  have hn : CharacterTheory.intertwiningRank
      ((Representation.trivial ℂ G (Fin 2 → ℂ)).comp (S).subtype)
      (Representation.trivial ℂ S ℂ) = 2 := Nat.cast_inj.mp (h.2.2.1.trans hs)
  exact ⟨h.1.trans hs, h.2.2.2.trans hn, hn⟩

end MathlibExtTest.GroupTheory.FrobeniusReciprocityCharacters
