/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.PartialRootedTripletParseCompatibility
public meta import CSLibExt.Computability.Languages.PartialRootedTripletParseCompatibility

import Mathlib.Tactic
open TripletSplit Finset
example : ¬Realizes (fun (a b c : Fin 4) => a < 3 ∧ b < 3 ∧ c < 3 ∧ a≠b ∧ b≠c ∧ a≠c) univ := by
  intro tree; let T := fun (a b c : Fin 4) => a < 3 ∧ b < 3 ∧ c < 3 ∧ a≠b ∧ b≠c ∧ a≠c
  let U : Finset (Fin 4) := {0,1,2}
  have h := ((compatible T univ).1 tree).2 U (subset_univ U) (by decide)
  exact (by decide : ¬∃ A : Finset (Fin 4),A ⊆ U ∧ A.Nonempty ∧ (U \ A).Nonempty ∧
    ∀ a ∈ U,∀ b ∈ U,∀ c ∈ U,T a b c → (a ∈ A ↔ b ∈ A)) h
