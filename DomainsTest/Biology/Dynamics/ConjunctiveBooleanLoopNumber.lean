/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.ConjunctiveBooleanLoopNumber

/-! The one-vertex graphs with and without a loop separate the two gcd/lcm conventions. -/

namespace ConjunctiveBooleanLoopNumberTest

open ConjunctiveBooleanNetwork Quiver Set

-- A self-loop really is a simple cycle of length one, so its gcd is one, not zero.
example : componentLoopNumber (1 : Matrix Unit Unit ℕ) () = 1 := by
  let := dependencyQuiver (1 : Matrix Unit Unit ℕ)
  let e : () ⟶ () := PLift.up (by decide : 0 < (1 : Matrix Unit Unit ℕ) () ())
  apply Nat.dvd_one.mp
  exact Nat.setGcd_dvd_of_mem ⟨(), rfl, e.toPath, by decide, by simp [Quiver.Hom.toPath], rfl⟩

-- Removing that edge leaves only the all-on state periodic; the empty state is transient.
example : (∅ : Set Unit) ∉ Function.periodicPts (rowInputs (0 : Matrix Unit Unit ℕ)).core := by
  rw [loopless_singleton.2.2.2.1, Set.mem_singleton_iff]
  exact Set.univ_nonempty.ne_empty.symm

end ConjunctiveBooleanLoopNumberTest
