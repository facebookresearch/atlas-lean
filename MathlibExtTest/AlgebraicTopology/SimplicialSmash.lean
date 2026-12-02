/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Functor.Const
import MathlibExt.AlgebraicTopology.SimplicialSmash

/-! # Tests for the pointed simplicial smash product -/

open CategoryTheory

namespace MathlibExtTest.SimplicialSmash

abbrev alphabet : Pointed := Pointed.of (none : Option Bool)

def collapseTrue : alphabet ⟶ alphabet where
  toFun x :=
    match (x : Option Bool) with
    | some false => some false
    | _ => none
  map_point := rfl

-- The two different wedge axes give the same class, namely the basepoint.
example :
    Pointed.smashMk alphabet alphabet (none, some true) =
      Pointed.smashMk alphabet alphabet (some false, none) := by
  calc
    Pointed.smashMk alphabet alphabet (none, some true) = (Pointed.smash alphabet alphabet).point :=
      (Pointed.smashMk_eq_point_iff alphabet alphabet _).2 (Or.inl rfl)
    _ = Pointed.smashMk alphabet alphabet (some false, none) :=
      ((Pointed.smashMk_eq_point_iff alphabet alphabet _).2 (Or.inr rfl)).symm

-- A shared nonbasepoint coordinate does not identify distinct non-wedge pairs.
example :
    Pointed.smashMk alphabet alphabet (some true, some true) ≠
      Pointed.smashMk alphabet alphabet (some false, some true) := by
  intro h
  rcases (Pointed.smashMk_eq_smashMk_iff alphabet alphabet _ _).1 h with hPair | ⟨hp, _⟩
  · have hFirst : (some true : Option Bool) = some false :=
      congrArg (fun p : Option Bool × Option Bool => p.1) hPair
    have hBool : true = false := Option.some.inj hFirst
    cases hBool
  · rcases hp with hb | hb <;> cases hb

-- Both input coordinates are nonbasepoints; only the first is sent to the basepoint.
example :
    (Pointed.smashMap collapseTrue (𝟙 alphabet)).toFun
        (Pointed.smashMk alphabet alphabet (some true, some false)) =
      (Pointed.smash alphabet alphabet).point := by
  rw [Pointed.smashMap_smashMk]
  exact (Pointed.smashMk_eq_point_iff alphabet alphabet _).2 (Or.inl rfl)

abbrev constantAlphabet : SimplicialObject Pointed :=
  (Functor.const (SimplexCategoryᵒᵖ)).obj alphabet

-- The zeroth face of a 1-simplex in the smash of the constant objects.
example :
    ((SimplicialObject.smash constantAlphabet constantAlphabet).δ (n := 0) 0).toFun
        (Pointed.smashMk alphabet alphabet (some true, some false)) =
      Pointed.smashMk alphabet alphabet (some true, some false) :=
  SimplicialObject.smash_map_smashMk constantAlphabet constantAlphabet
    (SimplexCategory.δ (0 : Fin 2)).op (some true, some false)

end MathlibExtTest.SimplicialSmash
