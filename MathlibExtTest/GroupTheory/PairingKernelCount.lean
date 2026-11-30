/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PairingKernelCount

set_option autoImplicit false

-- With trivial subgroups: a pairing of finite groups with trivial left kernel and
-- `Nat.card N ≤ Nat.card M` has trivial right kernel.
example {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Finite M] [Finite N]
    (P : M →+ N →+ AddCircle (1 : ℚ)) (hleft : ∀ a, (∀ a', P a a' = 0) → a = 0)
    (hcard : Nat.card N ≤ Nat.card M) (a' : N) (ha' : ∀ a, P a a' = 0) : a' = 0 := by
  have hc : Nat.card (N ⧸ (⊥ : AddSubgroup N)) ≤ Nat.card (M ⧸ (⊥ : AddSubgroup M)) := by
    rw [Nat.card_congr (QuotientAddGroup.quotientBot (G := N)).toEquiv,
      Nat.card_congr (QuotientAddGroup.quotientBot (G := M)).toEquiv]
    exact hcard
  simpa using AddMonoidHom.mem_of_rightKernel_of_natCard_le P ⊥ ⊥
    (fun a h => by simpa using hleft a h) (by simp) (by simp) hc a' ha'

-- The exact statement.
example {M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : M →+ N →+ AddCircle (1 : ℚ))
    (DM : AddSubgroup M) (DN : AddSubgroup N) [Finite (M ⧸ DM)] [Finite (N ⧸ DN)]
    (hleft : ∀ a, (∀ a', P a a' = 0) → a ∈ DM) (hkillM : ∀ a ∈ DM, ∀ a', P a a' = 0)
    (hkillN : ∀ a' ∈ DN, ∀ a, P a a' = 0)
    (hcard : Nat.card (N ⧸ DN) ≤ Nat.card (M ⧸ DM)) :
    ∀ a', (∀ a, P a a' = 0) → a' ∈ DN :=
  AddMonoidHom.mem_of_rightKernel_of_natCard_le P DM DN hleft hkillM hkillN hcard
