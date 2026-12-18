/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Perm
import MathlibExt.Combinatorics.Enumerative.Avoid321Vincular2143MaxPosition

set_option autoImplicit false

namespace MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

-- At length four, the extra forbidden permutation 2143 has its maximum in the third slot.
example : Nat.card {σ : Equiv.Perm (Fin 4) //
    ¬ HasPattern σ pat321 ∧ ¬ HasVincular2143 σ ∧ σ 2 = 3} = 4 := by
  simp only [hasPattern_pat321_iff, HasVincular2143]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

-- Appending a final maximum at length five gives the next odd Fibonacci boundary value.
example : Nat.card {σ : Equiv.Perm (Fin 5) //
    ¬ HasPattern σ pat321 ∧ ¬ HasVincular2143 σ ∧
      ∃ j : Fin 5, j.val + 1 = 5 ∧ (σ j).val + 1 = 5} = 13 :=
  avoid_321_vincular2143_max_position.2.1 5 (by decide)

end MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted
