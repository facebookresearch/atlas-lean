/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.IndecomposableGroup
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Group.ULift
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

open MetaMathlibExt Equiv

private abbrev C2 := Multiplicative (ZMod 2)
private abbrev S3 := Perm (Fin 3)
private abbrev s : S3 := swap 0 1
private abbrev t : S3 := swap 1 2

-- Independent checks on the orders and on the noncommutativity of the six permutations.
example : Fintype.card S3 = 6 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  decide

example : Fintype.card (alternatingGroup (Fin 3)) = 3 := by
  rw [card_alternatingGroup, Fintype.card_fin]
  decide

example : s * t ≠ t * s := by
  intro h
  exact (by decide : (s * t) (0 : Fin 3) ≠ (t * s) 0) (congrArg (fun p : S3 => p 0) h)

-- An even nonidentity permutation and an odd permutation independently witness that A₃
-- is nontrivial and proper. It is normal as a sign kernel.
example : ¬ IsSimpleGroup S3 := by
  intro h
  let _ := h
  have heven : s * t ∈ alternatingGroup (Fin 3) :=
    Perm.mul_mem_alternatingGroup_of_isSwap ⟨0, 1, by decide, rfl⟩ ⟨1, 2, by decide, rfl⟩
  have hodd : s ∉ alternatingGroup (Fin 3) := by simp [Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
  rcases Subgroup.Normal.eq_bot_or_eq_top (alternatingGroup (Fin 3)) with hb | ht
  · rw [hb] at heven
    exact (by decide : (s * t) (0 : Fin 3) ≠ 0)
      (congrArg (fun p : S3 => p 0) (Subgroup.mem_bot.mp heven))
  · exact hodd (ht.symm ▸ Subgroup.mem_top s)

example : IsIndecomposableGroup S3 := perm_fin_three_indecomposable_with_proper_normal_subgroup.1

-- The two factors of C₂ × C₂ are both nontrivial; the identity equivalence is a decomposition.
example : ¬ IsIndecomposableGroup (C2 × C2) := by
  intro h
  exact ((isIndecomposableGroup_iff.mp h).2 C2 C2).false (MulEquiv.refl _)

example : ¬ IsIndecomposableGroup PUnit := by
  intro h
  have := (isIndecomposableGroup_iff.mp h).1
  exact not_subsingleton PUnit inferInstance

-- Client of the simple-group implication: the cyclic group of order two is simple.
example : IsIndecomposableGroup C2 := by
  let : IsSimpleGroup C2 := isSimpleGroup_of_prime_card (p := 2) (by
    rw [Nat.card_eq_fintype_card]
    decide)
  exact isIndecomposableGroup_of_isSimpleGroup C2

-- The factor criterion also applies when the first factor is lifted out of the universe of S₃.
example (e : S3 ≃* ULift.{1} C2 × C2) : False :=
  (perm_fin_three_indecomposable_with_proper_normal_subgroup.1.subsingleton_factor e).elim
    (not_subsingleton _) (not_subsingleton _)
