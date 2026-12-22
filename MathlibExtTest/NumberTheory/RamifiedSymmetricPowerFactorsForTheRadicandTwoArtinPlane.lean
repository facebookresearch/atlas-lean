/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RamifiedSymmetricPowerFactorsForTheRadicandTwoArtinPlane

import Mathlib

open MvPolynomial

example (ζ : ℂ) (hz : IsPrimitiveRoot ζ 3) :
    let J := {i : Fin 7 // (3 : ℤ) ∣ (6 : ℤ) - 2 * i.val}
    ∃ (W : Submodule ℂ (homogeneousSubmodule (Fin 2) ℂ 6)) (S : Module.End ℂ W)
      (E : W ≃ₗ[ℂ] (J → ℂ)), Module.finrank ℂ W = 3 ∧
      Module.finrank ℂ (Module.End.eigenspace (M := ↥W) S (1 : ℂ)) = 2 ∧
      ∀ t : ℂ, LinearMap.det ((LinearMap.id : Module.End ℂ (J → ℂ)) - t • E.conj S) =
        (1 - t) ^ 2 * (1 + t) := by
  intro J
  obtain ⟨W, S, _, _, dim, fixed, _, E, _, factors⟩ :=
    MetaMathlibExt.ramified_symmetric_power_factors_for_the_radicand_two_artin_plane 6 ζ hz
  have card : Nat.card J = 3 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have a : (Nat.card J + (if Even 6 then 1 else 0)) / 2 = 2 := by rw [card]; decide
  have b : (Nat.card J - (if Even 6 then 1 else 0)) / 2 = 1 := by rw [card]; decide
  refine ⟨W, S, E, dim.trans card, fixed.trans a, ?_⟩
  intro t
  have e := congrArg₂ (fun i j : ℕ ↦ (1 - t) ^ i * (1 + t) ^ j) a b
  exact (factors t).1.trans (e.trans (by rw [pow_one]))

example (ζ : ℂ) (hz : IsPrimitiveRoot ζ 3) :
    ∃ W : Submodule ℂ (homogeneousSubmodule (Fin 2) ℂ 1), Module.finrank ℂ W = 0 := by
  obtain ⟨W, _, _, _, dim, _⟩ :=
    MetaMathlibExt.ramified_symmetric_power_factors_for_the_radicand_two_artin_plane 1 ζ hz
  refine ⟨W, dim.trans ?_⟩
  rw [Nat.card_eq_fintype_card]; decide +kernel
