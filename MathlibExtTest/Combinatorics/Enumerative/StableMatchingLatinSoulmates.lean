/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fintype.Perm
import MathlibExt.Combinatorics.Enumerative.StableMatchingLatinSoulmates

namespace MetaMathlibExt.StableMatchingSequences

open Finset Nat

private instance (M : Fin 2 → Equiv.Perm (Fin 2)) :
    Decidable (∀ r : Fin 2, Function.Injective fun i => M i r) :=
  inferInstanceAs (Decidable (∀ r i i' : Fin 2, M i r = M i' r → i = i'))

-- The two possible Latin squares have first columns `id` and the transposition. In the four
-- ordered pairs, two first-column compositions fix both women and two fix neither.
private theorem bothLatin_two_card (k : ℕ) :
    Nat.card {P : PreferenceProfile 2 //
        (∀ r : Fin 2, Function.Injective fun i => P.1 i r) ∧
        (∀ r : Fin 2, Function.Injective fun j => P.2 j r) ∧ soulmatePairCount P = k} =
      Nat.card {P : PreferenceProfile 2 //
        (∀ r : Fin 2, Function.Injective fun i => P.1 i r) ∧
        (∀ r : Fin 2, Function.Injective fun j => P.2 j r) ∧
          (univ.filter fun j => P.1 (P.2 j 0) 0 = j).card = k} := by
  apply Nat.card_congr (Equiv.subtypeEquivRight fun P => ?_)
  refine and_congr_right fun hM => and_congr_right fun _ => ?_
  rw [soulmatePairCount_eq_card_of_latin_men P hM]

example :
    Nat.card {P : PreferenceProfile 2 //
        (∀ r : Fin 2, Function.Injective fun i => P.1 i r) ∧
        (∀ r : Fin 2, Function.Injective fun j => P.2 j r) ∧ soulmatePairCount P = 0} = 2 := by
  rw [bothLatin_two_card, Nat.card_eq_fintype_card]
  decide

example :
    Nat.card {P : PreferenceProfile 2 //
        (∀ r : Fin 2, Function.Injective fun i => P.1 i r) ∧
        (∀ r : Fin 2, Function.Injective fun j => P.2 j r) ∧ soulmatePairCount P = 1} = 0 := by
  rw [bothLatin_two_card, Nat.card_eq_fintype_card]
  decide

example :
    Nat.card {P : PreferenceProfile 2 //
        (∀ r : Fin 2, Function.Injective fun i => P.1 i r) ∧
        (∀ r : Fin 2, Function.Injective fun j => P.2 j r) ∧ soulmatePairCount P = 2} = 2 := by
  rw [bothLatin_two_card, Nat.card_eq_fintype_card]
  decide

example :
    (Nat.card {P : PreferenceProfile 0 //
        (∀ r : Fin 0, Function.Injective fun i => P.1 i r) ∧
        (∀ r : Fin 0, Function.Injective fun j => P.2 j r) ∧ soulmatePairCount P = 0} : ℚ) = 1 := by
  rw [mutually_latin_soulmate_profiles_card (n := 0) (k := 0), latinSquareCount_zero]
  simp

example :
    Nat.card {P : PreferenceProfile 2 //
        (∀ r : Fin 2, Function.Injective fun i => P.1 i r) ∧ soulmatePairCount P = 1} = 4 := by
  let e := Equiv.subtypeEquivRight (p := fun P : PreferenceProfile 2 =>
    (∀ r : Fin 2, Function.Injective fun i => P.1 i r) ∧ soulmatePairCount P = 1)
    (q := fun P => (∀ r : Fin 2, Function.Injective fun i => P.1 i r) ∧
      (univ.filter fun j => P.1 (P.2 j 0) 0 = j).card = 1)
    (fun P => and_congr_right fun hM => by rw [soulmatePairCount_eq_card_of_latin_men P hM])
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

example :
    Nat.card {P : PreferenceProfile 0 //
        (∀ r : Fin 0, Function.Injective fun i => P.1 i r) ∧ soulmatePairCount P = 0} = 1 := by
  rw [men_latin_soulmate_profiles_card (n := 0) (k := 0), latinSquareCount_zero]
  decide

example :
    Nat.card {P : PreferenceProfile 1 //
        (∀ r : Fin 1, Function.Injective fun i => P.1 i r) ∧ soulmatePairCount P = 2} = 0 := by
  rw [men_latin_soulmate_profiles_card (n := 1) (k := 2)]
  simp

end MetaMathlibExt.StableMatchingSequences
