/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.HouseholdReproductionNumber
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for household case counts and threshold theorems -/

namespace DomainsTest.Biology.Epidemiology.HouseholdReproductionNumber

open Filter Topology MeasureTheory MathlibExt.Probability
open WantedExt.Biology.Epidemiology.HouseholdReproductionNumberWanted
open Domains.Biology.Epidemiology.HouseholdReproductionNumber

-- Synthetic weights to distinguish the three coordinates, not a three-person epidemic.
private def weights : Fin 3 → ℝ := ![1, 2, 3]

private def shift : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 0, 0, 0]

private lemma fixture_matrix : householdMatrix 0 weights = shift := by
  calc
    householdMatrix 0 weights =
        !![0 * 1 + 0, 0 + 1, 0 + 0; 0 * 2 + 0, 0 + 0, 0 + 1; 0 * 3 + 0, 0 + 0, 0 + 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    _ = shift := by norm_num [shift]

private noncomputable def casesFromMatrix (A : Matrix (Fin 3) (Fin 3) ℝ) (n : ℕ) : ℝ :=
  ∑ i, weights i * Matrix.vecMul (Pi.single 0 1) (A ^ n) i

-- Evaluate the concrete model at each of the first three generations, then multiply out the shift.
example : expectedCases 0 weights 0 = 1 ∧ expectedCases 0 weights 1 = 2 ∧
    expectedCases 0 weights 2 = 3 := by
  have h0 : expectedCases 0 weights 0 = casesFromMatrix (householdMatrix 0 weights) 0 := rfl
  have h1 : expectedCases 0 weights 1 = casesFromMatrix (householdMatrix 0 weights) 1 := rfl
  have h2 : expectedCases 0 weights 2 = casesFromMatrix (householdMatrix 0 weights) 2 := rfl
  rw [h0, h1, h2, fixture_matrix]
  norm_num [casesFromMatrix, Matrix.single_one_vecMul, Matrix.row_apply, Matrix.one_apply,
    pow_two, Matrix.mul_apply, Fin.sum_univ_three, weights, shift]

private lemma fixture_cases_eq_zero (n : ℕ) (hn : 3 ≤ n) :
    casesFromMatrix (householdMatrix 0 weights) n = 0 := by
  have hcube : shift ^ 3 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pow_three, Matrix.mul_apply, Fin.sum_univ_three, shift]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp [casesFromMatrix, fixture_matrix, pow_add, hcube]

-- Check the entire powered zero tail from the vanishing cube of the concrete shift.
example (n : ℕ) (hn : 3 ≤ n) :
    casesFromMatrix (householdMatrix 0 weights) n ^ ((1 : ℝ) / n) = 0 := by
  rw [fixture_cases_eq_zero n hn]
  exact Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega)))

-- Check the first zero directly for the public case-count definition, too.
example : expectedCases 0 weights 3 ^ ((1 : ℝ) / (3 : ℕ)) = 0 := by
  have h3 : expectedCases 0 weights 3 = casesFromMatrix (householdMatrix 0 weights) 3 := rfl
  rw [h3, fixture_cases_eq_zero 3 (by decide)]
  exact Real.zero_rpow (by norm_num)

-- The same concrete data are accepted by the limit theorem.
example : Tendsto (fun n : ℕ => expectedCases 0 weights n ^ ((1 : ℝ) / n)) atTop (𝓝 0) := by
  apply tendsto_expectedCases_rpow_of_zero (by decide : 0 < 3)
  · rfl
  · intro i
    fin_cases i <;> norm_num [weights]

-- With `μ_G = 1` and `μ = ![1, 1]`, `R* = 2 > 1` so `ρ(A) > 1` and `x_n^(1/n) → ρ(A)`.
example : 1 < spectralRadiusReal (householdMatrix 1 (![1, 1] : Fin 2 → ℝ)) := by
  have h := (spectralRadius_threshold (by decide : 0 < 2) 1 ![1, 1]
    zero_lt_one rfl (fun i => by fin_cases i <;> norm_num)).2.2
  exact h.mpr (by norm_num [householdR, Fin.sum_univ_two])

-- With `μ_G = 1/3` and `μ = ![1, 1]`, `R* = 2/3 < 1` so `ρ(A) < 1`.
example : spectralRadiusReal (householdMatrix (1 / 3) (![1, 1] : Fin 2 → ℝ)) < 1 := by
  have h := (spectralRadius_threshold (by decide : 0 < 2) (1 / 3) ![1, 1]
    (by norm_num) rfl (fun i => by fin_cases i <;> norm_num)).1
  exact h.mpr (by norm_num [householdR, Fin.sum_univ_two])

-- Per-generation growth limit for `μ_G = 1` and `μ = ![1, 1]`.
example : Tendsto (fun n : ℕ => expectedCases 1 (![1, 1] : Fin 2 → ℝ) n ^ ((1 : ℝ) / n)) atTop
    (𝓝 (spectralRadiusReal (householdMatrix 1 (![1, 1] : Fin 2 → ℝ)))) :=
  tendsto_expectedCases_rpow (by decide : 0 < 2) 1 ![1, 1] zero_lt_one rfl
    (fun i => by fin_cases i <;> norm_num)

-- Dirac offspring law at `2` has mean `2 = R*` (`μ_G = 1`, `μ = ![1, 1]`), so extinction prob < 1.
example : GaltonWatson.extinctionProb (Measure.dirac (2 : ℕ)) < 1 := by
  refine (extinctionProb_lt_one_iff (by decide : 0 < 2) 1 ![1, 1] zero_lt_one rfl
    (fun i => by fin_cases i <;> norm_num) (Measure.dirac 2) ?_ ?_).mpr ?_
  · rw [GaltonWatson.mean, lintegral_dirac]
    norm_num [householdR, Fin.sum_univ_two]
  · simp
  · have h := (spectralRadius_threshold (by decide : 0 < 2) 1 ![1, 1]
      zero_lt_one rfl (fun i => by fin_cases i <;> norm_num)).2.2
    exact h.mpr (by norm_num [householdR, Fin.sum_univ_two])

end DomainsTest.Biology.Epidemiology.HouseholdReproductionNumber
