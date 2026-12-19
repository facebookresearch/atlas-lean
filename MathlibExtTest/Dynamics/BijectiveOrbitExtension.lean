/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.BijectiveOrbitExtension

open Function

private theorem successor_inj : Injective Nat.succ := fun _ _ h ↦ Nat.succ.inj h

-- Going backward from zero gives a state that was not in the original space.
example : ¬ ∃ n, bijectiveOrbitClass Nat.succ successor_inj n 0 =
    bijectiveOrbitClass Nat.succ successor_inj 0 1 := by
  rintro ⟨n, h⟩
  have impossible := (bijectiveOrbitClass_eq_iff Nat.succ successor_inj n 0 0 1).mp h
  exact Nat.succ_ne_zero n impossible

example : bijectiveOrbitEquiv Nat.succ successor_inj
    (bijectiveOrbitClass Nat.succ successor_inj 0 1) =
      bijectiveOrbitClass Nat.succ successor_inj 0 0 :=
  (bijectiveOrbitEquiv Nat.succ successor_inj).apply_symm_apply
    (bijectiveOrbitClass Nat.succ successor_inj 0 0)

-- The extension of the original inclusion into this bijective system is the identity.
example : ∃ d : Quotient (bijectiveOrbitSetoid Nat.succ successor_inj) →
      Quotient (bijectiveOrbitSetoid Nat.succ successor_inj), d = id := by
  let E := bijectiveOrbitEquiv Nat.succ successor_inj
  obtain ⟨d, _, _, unique⟩ := existsUnique_bijectiveOrbitFactor Nat.succ successor_inj E _
    (bijectiveOrbitClass_zero_semiconj Nat.succ successor_inj)
  exact ⟨d, (unique id (fun _ ↦ rfl) (fun _ ↦ rfl)).symm⟩
