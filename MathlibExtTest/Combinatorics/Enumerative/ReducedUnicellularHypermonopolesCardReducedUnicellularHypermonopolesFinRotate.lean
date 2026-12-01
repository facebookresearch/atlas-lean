/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ReducedUnicellularHypermonopolesCardReducedUnicellularHypermonopolesFinRotate

namespace MathlibExtTest.Combinatorics.Enumerative.ReducedUnicellularHypermonopolesCardReducedUnicellularHypermonopolesFinRotate

open MetaMathlibExt

-- With one hyperedge cycle the sum has a single term: `r(5, 1) = H(5, 1) = 8`.
example : (Fintype.card {α : Equiv.Perm (Fin 5) //
    cycleQuotientCount (α⁻¹ * finRotate 5) = 1 ∧ (∀ i, α i ≠ i) ∧
      cycleQuotientCount α = 1} : ℤ) = 8 := by
  have h := card_reduced_unicellular_hypermonopoles_finRotate (n := 5) (k := 1)
    (by decide) (by decide) (by decide)
  rw [h]
  decide

-- With two hyperedge cycles the sum alternates: `r(4, 2) = H(4, 2) - 4 * H(3, 1) = 1`.
example : (Fintype.card {α : Equiv.Perm (Fin 4) //
    cycleQuotientCount (α⁻¹ * finRotate 4) = 1 ∧ (∀ i, α i ≠ i) ∧
      cycleQuotientCount α = 2} : ℤ) = 1 := by
  have h := card_reduced_unicellular_hypermonopoles_finRotate (n := 4) (k := 2)
    (by decide) (by decide) (by decide)
  rw [h]
  decide

-- A larger single-term instance: `r(7, 1) = H(7, 1) = 180`.
example : (Fintype.card {α : Equiv.Perm (Fin 7) //
    cycleQuotientCount (α⁻¹ * finRotate 7) = 1 ∧ (∀ i, α i ≠ i) ∧
      cycleQuotientCount α = 1} : ℤ) = 180 := by
  have h := card_reduced_unicellular_hypermonopoles_finRotate (n := 7) (k := 1)
    (by decide) (by decide) (by decide)
  rw [h]
  decide

-- A larger alternating instance: `r(6, 2) = H(6, 2) - 6 * H(5, 1) = 36`.
example : (Fintype.card {α : Equiv.Perm (Fin 6) //
    cycleQuotientCount (α⁻¹ * finRotate 6) = 1 ∧ (∀ i, α i ≠ i) ∧
      cycleQuotientCount α = 2} : ℤ) = 36 := by
  have h := card_reduced_unicellular_hypermonopoles_finRotate (n := 6) (k := 2)
    (by decide) (by decide) (by decide)
  rw [h]
  decide

-- Hence on four points with two hyperedge cycles a reduced example exists.
example : 0 < Fintype.card {α : Equiv.Perm (Fin 4) //
    cycleQuotientCount (α⁻¹ * finRotate 4) = 1 ∧ (∀ i, α i ≠ i) ∧
      cycleQuotientCount α = 2} := by
  have hval : (Fintype.card {α : Equiv.Perm (Fin 4) //
      cycleQuotientCount (α⁻¹ * finRotate 4) = 1 ∧ (∀ i, α i ≠ i) ∧
        cycleQuotientCount α = 2} : ℤ) = 1 := by
    have h := card_reduced_unicellular_hypermonopoles_finRotate (n := 4) (k := 2)
      (by decide) (by decide) (by decide)
    rw [h]
    decide
  omega

end MathlibExtTest.Combinatorics.Enumerative.ReducedUnicellularHypermonopolesCardReducedUnicellularHypermonopolesFinRotate
