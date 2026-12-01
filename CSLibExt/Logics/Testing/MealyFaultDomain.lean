/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Testing.MealyConformance
import Mathlib.Data.Fintype.Card

/-! # State counts for bounded Mealy-machine fault domains -/

public section

set_option autoImplicit false

namespace Cslib.Automata.MealyMachine

/-- **Fault-domain membership on an enumerated state space.** For a Mealy machine whose
state type has a `Fintype` instance, membership in the fault domain at bound $m$ is equivalent
to its state count being at most $m$, including states unreachable from the start. -/
theorem inFaultDomain_iff_card_le {T I O : Type*} [Fintype T]
    (M : MealyMachine T I O) (m : ℕ) : M.InFaultDomain m ↔ Fintype.card T ≤ m := by
  unfold InFaultDomain
  rw [Nat.card_eq_fintype_card]
  exact and_iff_right (inferInstance : Finite T)

end Cslib.Automata.MealyMachine
