/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.PolymerMolarMassAverages
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for polymer molar-mass averages and dispersity

The example of the card: one chain of molar mass `1` and one of molar mass `3` have `Mn = 2`,
`Mw = 5/2` and `D = 5/4`; adding a class with zero count changes nothing. A sample whose occupied
classes share one molar mass has dispersity one, whatever the masses of its empty classes.
-/

namespace DomainsTest.Chemistry.PolymerMolarMassAverages

open WantedExt.Chemistry Domains.Chemistry.PolymerMolarMassAverages

-- Equal numbers of chains of molar masses `1` and `3`: `Mn = 2`, `Mw = 5/2`, `D = 5/4`.
example : (molarMassAverages ![1, 1] ![(1 : ℝ), 3] (by decide)
    (fun i => by fin_cases i <;> norm_num)).1 = (2, 5 / 2, 5 / 4) := by
  obtain ⟨h1, h2, h3, -⟩ := (molarMassAverages ![1, 1] ![(1 : ℝ), 3] (by decide)
    (fun i => by fin_cases i <;> norm_num)).2
  simp only [Chemistry.Amounts.molarMass, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_one] at h1 h2
  norm_num at h1 h2
  refine Prod.ext h1 (Prod.ext h2 ?_)
  rw [h3, h1, h2]
  norm_num

-- A third class with zero count and molar mass `7` leaves the three values unchanged.
example : (molarMassAverages ![1, 1, 0] ![(1 : ℝ), 3, 7] (by decide)
    (fun i => by fin_cases i <;> norm_num)).1 = (2, 5 / 2, 5 / 4) := by
  obtain ⟨h1, h2, h3, -⟩ := (molarMassAverages ![1, 1, 0] ![(1 : ℝ), 3, 7] (by decide)
    (fun i => by fin_cases i <;> norm_num)).2
  simp only [Chemistry.Amounts.molarMass, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Nat.cast_one, Nat.cast_zero, Matrix.tail_cons,
    Matrix.head_cons] at h1 h2
  norm_num at h1 h2
  refine Prod.ext h1 (Prod.ext h2 ?_)
  rw [h3, h1, h2]
  norm_num

-- Occupied classes of molar mass `2` and an empty class of molar mass `5`: dispersity one.
example : (molarMassAverages ![3, 0, 4] ![(2 : ℝ), 5, 2] (by decide)
    (fun i => by fin_cases i <;> norm_num)).1.2.2 = 1 := by
  refine ((molarMassAverages_one_le_dispersity_and_eq_one_iff ![3, 0, 4] ![(2 : ℝ), 5, 2]
    (by decide) (fun i => by fin_cases i <;> norm_num)).2.2.1).2 ?_
  intro i j hi hj
  fin_cases i <;> fin_cases j <;> simp_all

-- Two occupied classes of different molar masses: the dispersity exceeds one.
example : 1 < (molarMassAverages ![1, 1] ![(1 : ℝ), 3] (by decide)
    (fun i => by fin_cases i <;> norm_num)).1.2.2 := by
  obtain ⟨-, hle, hiff, -, -⟩ := molarMassAverages_one_le_dispersity_and_eq_one_iff ![1, 1]
    ![(1 : ℝ), 3] (by decide) (fun i => by fin_cases i <;> norm_num)
  refine lt_of_le_of_ne hle fun h => ?_
  have := hiff.1 h.symm 0 1 (by decide) (by decide)
  norm_num at this

-- The form in terms of the sums: `(1 + 3)² = 16 < 2 · 10`.
example : (∑ i, ((![1, 1] : Fin 2 → ℕ) i : ℝ) * (![(1 : ℝ), 3] : Fin 2 → ℝ) i) ^ 2 <
    (∑ i, ((![1, 1] : Fin 2 → ℕ) i : ℝ)) *
      ∑ i, ((![1, 1] : Fin 2 → ℕ) i : ℝ) * (![(1 : ℝ), 3] : Fin 2 → ℝ) i ^ 2 := by
  obtain ⟨-, -, -, hle, hiff⟩ := molarMassAverages_one_le_dispersity_and_eq_one_iff ![1, 1]
    ![(1 : ℝ), 3] (by decide) (fun i => by fin_cases i <;> norm_num)
  refine lt_of_le_of_ne hle fun h => ?_
  have := hiff.1 h 0 1 (by decide) (by decide)
  norm_num at this

end DomainsTest.Chemistry.PolymerMolarMassAverages
