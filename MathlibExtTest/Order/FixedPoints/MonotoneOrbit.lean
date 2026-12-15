/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the LICENSE file in
this source tree.
-/

module

import MathlibExt.Order.FixedPoints.MonotoneOrbit
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Prod

open Function

namespace Order

private def swapPair (x : Fin 2 × Fin 2) : Fin 2 × Fin 2 := (x.2, x.1)
private theorem swapPair_monotone : Monotone swapPair := fun _ _ h ↦ ⟨h.2, h.1⟩

-- These distinct points are on a monotone orbit but are not comparable.
example : swapPair^[2] ((0, 1) : Fin 2 × Fin 2) = (0, 1) ∧
    swapPair^[1] ((0, 1) : Fin 2 × Fin 2) = (1, 0) := by decide

example : ¬ ((0, 1) : Fin 2 × Fin 2) ≤ (1, 0) := by
  intro h
  have e := periodic_iterates_eq_of_le swapPair_monotone (x := (0, 1))
    (p := 2) (by decide) (by decide) 0 1 h
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst e)

private def capStep (x : Fin 3) : Fin 3 := ⟨min (x.val + 1) 2, by omega⟩

private theorem capStep_monotone : Monotone capStep := by
  intro a b h
  change a.val ≤ b.val at h
  change min (a.val + 1) 2 ≤ min (b.val + 1) 2
  exact min_le_min_right _ (Nat.succ_le_succ h)

-- The longest chain run through 0, 1, 2 first becomes constant at time two.
example : capStep^[1] (0 : Fin 3) ≠ capStep^[2] 0 ∧
    capStep^[2] (0 : Fin 3) = capStep^[3] 0 := by decide

example : ∃ start < 3, ∀ n ≥ start, capStep^[n + 1] (0 : Fin 3) = capStep^[n] 0 := by
  simpa using monotone_linear_orbit_stabilizes_of_fintype capStep_monotone (0 : Fin 3)

end Order
