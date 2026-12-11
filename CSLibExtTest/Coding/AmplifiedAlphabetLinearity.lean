/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Coding.AmplifiedAlphabetLinearity
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

namespace AmplifiedAlphabetTest

open Cslib.CodingTheory.AmplifiedAlphabet Module
private abbrev F := GaloisField 2 2
private abbrev K := ZMod 2

-- Instantiate an actual degree-two extension and an explicit basis identification of the
-- two-bit alphabet, rather than assuming the existence of the characteristic-two counterexample.
private noncomputable def φ : (Bool → K) ≃ₗ[K] F :=
  (LinearEquiv.funCongrLeft K K (Fintype.equivFinOfCardEq (by decide : Fintype.card Bool = 2)).symm).trans
    (((finBasis K F).reindex (finCongr (GaloisField.finrank 2 (by decide)))).equivFun.symm)

example : let swap (j d : Bool) := if j then !d else d
    ¬∃ B : Submodule F (Bool → F), B.restrictScalars K = (group φ swap).range :=
  reversed_blocks φ

-- With the *same* neighbor order at both output positions the same input code instead
-- gives the diagonal. It is an extension-linear code. Only the order of the two slots changed.
example : ((LinearMap.pi fun _ : Bool ↦ (LinearMap.id : F →ₗ[F] F)).range).restrictScalars K =
    (group φ (fun (_ d : Bool) ↦ d)).range := by
  ext v
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨φ.symm a, funext fun b ↦ ?_⟩
    simp [group]
  · rintro ⟨x, rfl⟩; exact ⟨φ x, rfl⟩

end AmplifiedAlphabetTest
