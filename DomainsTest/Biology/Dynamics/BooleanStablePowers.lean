/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.BooleanStablePowers

/-! Clients of the Boolean specialization of stable powers. -/

namespace BooleanStablePowersTest

open Function Domains.Biology.Dynamics.BooleanStablePowers

-- On the one-bit cube every update first repeats by its second power.
private theorem oneBit (update : (Fin 1 → Bool) → (Fin 1 → Bool)) :
    ∃ p ≤ 2, IsLeast {k | ∃ q > 0, update^[k] = update^[k + q]} p := by
  obtain ⟨p, hp, first, -⟩ := boolean_stable_powers update
  exact ⟨p, by simpa using hp, first⟩

-- The identity update repeats at once with period one, though it is not constant.
private theorem identityUpdate :
    recurrentPeriod (id : (Fin 2 → Bool) → (Fin 2 → Bool)) = 1 := by
  obtain ⟨p, -, -, -, -, -, -, -, one⟩ := boolean_stable_powers (id : (Fin 2 → Bool) → _)
  exact one.mpr (by simp)

end BooleanStablePowersTest
