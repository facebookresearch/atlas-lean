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
    (P : M →+ N →+ AddCircle (1 : ℚ)) (hleft : P.ker = ⊥) (hcard : Nat.card N ≤ Nat.card M) :
    P.flip.ker = ⊥ := by
  have hc : Nat.card (N ⧸ (⊥ : AddSubgroup N)) ≤ Nat.card (M ⧸ (⊥ : AddSubgroup M)) := by
    rw [Nat.card_congr (QuotientAddGroup.quotientBot (G := N)).toEquiv,
      Nat.card_congr (QuotientAddGroup.quotientBot (G := M)).toEquiv]
    exact hcard
  exact AddMonoidHom.ker_flip_eq_of_natCard_le P hleft.le bot_le hc

-- The exact statement for the right kernel.
example {M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : M →+ N →+ AddCircle (1 : ℚ))
    {DM : AddSubgroup M} {DN : AddSubgroup N} [Finite (N ⧸ DN)] (hDM : P.ker ≤ DM)
    (hDN : DN ≤ P.flip.ker) (hcard : Nat.card (N ⧸ DN) ≤ Nat.card (M ⧸ DM)) :
    P.flip.ker = DN :=
  AddMonoidHom.ker_flip_eq_of_natCard_le P hDM hDN hcard

-- The exact statement for the left kernel.
example {M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : M →+ N →+ AddCircle (1 : ℚ))
    {DM : AddSubgroup M} {DN : AddSubgroup N} [Finite (N ⧸ DN)] (hDM : P.ker ≤ DM)
    (hDN : DN ≤ P.flip.ker) (hcard : Nat.card (N ⧸ DN) ≤ Nat.card (M ⧸ DM)) :
    P.ker = DM :=
  AddMonoidHom.ker_eq_of_natCard_le P hDM hDN hcard

-- The elementwise form: an element of `N` paired to zero with all of `M` lies in `DN`.
example {M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : M →+ N →+ AddCircle (1 : ℚ))
    {DM : AddSubgroup M} {DN : AddSubgroup N} [Finite (N ⧸ DN)] (hDM : P.ker ≤ DM)
    (hDN : DN ≤ P.flip.ker) (hcard : Nat.card (N ⧸ DN) ≤ Nat.card (M ⧸ DM)) (a' : N)
    (ha' : ∀ a, P a a' = 0) : a' ∈ DN := by
  rw [← AddMonoidHom.ker_flip_eq_of_natCard_le P hDM hDN hcard]
  exact AddMonoidHom.mem_ker.mpr (AddMonoidHom.ext ha')
