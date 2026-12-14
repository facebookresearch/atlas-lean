/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.Matching.Contracts.WeakSubstitutes

/-! # Tests for unilateral and bilateral substitutes

The two conditions differ from substitutes only in which menus they look at, so the tests pin
which menus each one covers: the witness that separates them, the orientation of the
implication each one makes, and that both hold vacuously for a hospital that chooses nothing.
-/

open Finset MathlibExt.GameTheory.Matching.Contracts

namespace MathlibExtTest.GameTheory.Matching.Contracts.WeakSubstitutesTests

/-! ### The example of two specialists or one generalist -/

/-- The hospital takes the generalist contract `0` over the single specialist `3`. -/
private example : specialistPairChoice.choose {0, 3} = {0} := by decide

/-- Offered the second specialist as well, it drops the generalist and takes both specialists,
so the contract `3` it had rejected is now chosen. -/
private example : specialistPairChoice.choose {0, 1, 3} = {1, 3} := by decide

/-- That is the witness against unilateral substitutes: the doctor of the rejected contract
`3` is absent from the menu `{0}`, but the doctor of the added contract `1` is not, which is
why bilateral substitutes survives it. -/
private example : exampleDoctor 3 ∉ ({0} : Finset (Fin 4)).image exampleDoctor := by decide

private example : exampleDoctor 1 ∈ ({0} : Finset (Fin 4)).image exampleDoctor := by decide

/-! ### What each condition rules out -/

/-- Unilateral substitutes looks at every added contract, and so fails here. -/
private example : ¬ UnilateralSubstitutes exampleDoctor specialistPairChoice := by
  unfold UnilateralSubstitutes; decide

/-- Bilateral substitutes looks only at added contracts whose doctor is absent from the menu,
and so holds. -/
private example : BilateralSubstitutes exampleDoctor specialistPairChoice := by
  unfold BilateralSubstitutes; decide

/-- Substitutes looks at every menu, and so fails for the hospital with one position in each
of two specialties. -/
private example : ¬ crossSpecialtyChoice.Substitutes := by
  unfold ChoiceFn.Substitutes; decide

/-- Unilateral substitutes looks only at menus holding no other contract of the rejected
contract's doctor, and so holds for that hospital. -/
private example : UnilateralSubstitutes exampleDoctor crossSpecialtyChoice := by
  unfold UnilateralSubstitutes; decide

/-! ### The implications -/

/-- The implications run from the strongest condition to the weakest, and the two examples show
that neither reverses. -/
private example : UnilateralSubstitutes exampleDoctor crossSpecialtyChoice ∧
    BilateralSubstitutes exampleDoctor crossSpecialtyChoice :=
  ⟨by unfold UnilateralSubstitutes; decide,
    bilateralSubstitutes_of_unilateralSubstitutes (by unfold UnilateralSubstitutes; decide)⟩

/-- A hospital that chooses nothing satisfies all three conditions. -/
private def nothingChoice : ChoiceFn (Fin 4) where
  choose _ := ∅
  choose_subset _ := empty_subset _

private example : nothingChoice.Substitutes := fun _ _ _ => by simp [nothingChoice]

private example : UnilateralSubstitutes exampleDoctor nothingChoice :=
  unilateralSubstitutes_of_substitutes _ fun _ _ _ => by simp [nothingChoice]

/-- The conditions are about one hospital's own choice function, so they say nothing about a
contract that the hospital never chooses from any menu. -/
private example (d : Fin 4 → Fin 2) : UnilateralSubstitutes d nothingChoice :=
  fun _ _ _ _ _ => by simp [nothingChoice]

end MathlibExtTest.GameTheory.Matching.Contracts.WeakSubstitutesTests
