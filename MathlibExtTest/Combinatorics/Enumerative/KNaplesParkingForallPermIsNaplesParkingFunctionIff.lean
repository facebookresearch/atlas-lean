/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.KNaplesParkingForallPermIsNaplesParkingFunctionIff
import Mathlib.Tactic.IntervalCases

/-!
# Tests for every rearrangement of a Naples parking preference

The preference `(3, 3, 2)` parks with backward allowance one in its given order, but its
ascending rearrangement fails. Allowance two makes every rearrangement park.

## References

* J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
  *Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
  Article A44, Corollary 2.7 (published as Corollary 1).
-/

namespace MathlibExtTest.Combinatorics.Enumerative

namespace KNaplesParkingForallPermIsNaplesParkingFunctionIff

open MetaMathlibExt

example : IsNaplesParkingFunction 1 ![3, 3, 2] := by decide

example : ¬ IsNaplesParkingFunction 1 ![2, 3, 3] := by decide

example : ∀ σ : Equiv.Perm (Fin 3), IsNaplesParkingFunction 2 (![3, 3, 2] ∘ σ) := by
  apply (forall_perm_isNaplesParkingFunction_iff (by decide)).mpr
  intro i hi hneg
  interval_cases i <;> first
    | exact ⟨5, by decide, by decide, by decide, by decide⟩
    | (exfalso; revert hneg; decide)

example : ¬ ∀ σ : Equiv.Perm (Fin 3), IsNaplesParkingFunction 1 (![3, 3, 2] ∘ σ) := by
  intro h
  have hp := (forall_perm_isNaplesParkingFunction_iff (by decide)).mp h
  obtain ⟨j, hj, hbound, _, hheight⟩ := hp 0 (by decide) (by decide)
  have hcases : j = 2 ∨ j = 3 := by omega
  rcases hcases with rfl | rfl <;> revert hheight <;> decide

end KNaplesParkingForallPermIsNaplesParkingFunctionIff

end MathlibExtTest.Combinatorics.Enumerative
