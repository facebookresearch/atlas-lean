/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.UnitaryRedhefferMultiplicity
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormDet
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormRank
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Simproc.Factors

/-!
# Small unitary Redheffer matrices

The determinant computations use the actual entries, independently of the multiplicity formula.
The dimension of the eigenspace at one is computed separately from the rank of the shifted matrix.
-/

namespace Matrix.UnitaryRedheffer.Test

open Polynomial

local notation "R" => unitaryDivisorRedheffer

-- Divisibility must take the whole prime-power block. Indices are one less than the labels.
private theorem primePower_entries : (2 : ℕ) ∣ 4 ∧ ¬ Nat.Coprime 2 (4 / 2) ∧
    R 4 1 3 = 0 ∧ R 12 1 11 = 0 ∧ R 12 3 11 = 1 := by decide

-- The singleton has multiplicity one: dropping `2 ≤ n` would incorrectly give zero here.
example : (R 1).charpoly.rootMultiplicity 1 = 1 := by
  rw [charpoly, det_fin_one, charmatrix_apply_eq]
  change (X - C (1 : ℚ)).rootMultiplicity 1 = 1
  exact rootMultiplicity_X_sub_C_self

example : (R 2).charpoly = (X - 1) ^ 2 - 1 := by
  rw [charpoly, det_fin_two]
  simp +decide [unitaryDivisorRedheffer]
  ring

-- At four the labels 2, 3 and 4 are pairwise incomparable under unitary divisibility.
private theorem charpoly_four : (R 4).charpoly = (X - 1) ^ 4 - 3 * (X - 1) ^ 2 := by
  let t : ℚ[X] := X - 1
  have h : (R 4).charmatrix = !![t, -1, -1, -1; -1, t, 0, 0;
      -1, 0, t, 0; -1, 0, 0, t] := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp +decide [unitaryDivisorRedheffer, t]
  rw [charpoly, h]
  eval_det
  ring

-- Ordinary divisibility adds the edge `2 → 4` and a negative linear term after shifting.
private def ordinaryFour : Matrix (Fin 4) (Fin 4) ℚ := fun i j ↦
  if j.val = 0 ∨ (i.val + 1) ∣ (j.val + 1) then 1 else 0

example : ordinaryFour.charpoly = (X - 1) ^ 4 - 3 * (X - 1) ^ 2 - (X - 1) := by
  let t : ℚ[X] := X - 1
  have h : ordinaryFour.charmatrix =
      !![t, -1, -1, -1; -1, t, 0, -1; -1, 0, t, 0; -1, 0, 0, t] := by
    ext i j : 1
    rw [charmatrix_apply, diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp +decide [ordinaryFour, t]
  rw [charpoly, h]
  eval_det
  ring

private theorem charpoly_six : (R 6).charpoly =
    (X - 1) ^ 6 - 5 * (X - 1) ^ 4 - 2 * (X - 1) ^ 3 := by
  let t : ℚ[X] := X - 1
  have h : (R 6).charmatrix = !![t, -1, -1, -1, -1, -1; -1, t, 0, 0, 0, -1;
      -1, 0, t, 0, 0, -1; -1, 0, 0, t, 0, 0; -1, 0, 0, 0, t, 0; -1, 0, 0, 0, 0, t] := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp +decide [unitaryDivisorRedheffer, t]
  rw [charpoly, h]
  eval_det
  ring

-- There are two strict chains of length two (`1,2,6` and `1,3,6`); their sign is negative.
example : ((R 6).charpoly.comp (X + 1)).coeff 3 = -2 := by
  norm_num [charpoly_six, sub_comp, mul_comp, pow_comp, coeff_sub, coeff_X_pow, coeff_mul_X_pow']

private theorem multiplicity_of_factor {p q : ℚ[X]} {m : ℕ}
    (hp : p = q * (X - 1) ^ m) (hq : q.eval 1 ≠ 0) : p.rootMultiplicity 1 = m := by
  have hn : q ≠ 0 := fun h ↦ hq (by simp [h])
  rw [hp, ← (show C (1 : ℚ) = 1 from map_one _), rootMultiplicity_mul_X_sub_C_pow hn,
    rootMultiplicity_eq_zero hq, Nat.zero_add]

example : (R 4).charpoly.rootMultiplicity 1 = 2 := by
  apply multiplicity_of_factor (q := (X - 1) ^ 2 - 3)
  · rw [charpoly_four]; ring
  · norm_num

example : (R 6).charpoly.rootMultiplicity 1 = 3 := by
  apply multiplicity_of_factor (q := (X - 1) ^ 3 - 5 * (X - 1) - 2)
  · rw [charpoly_six]; ring
  · norm_num

-- Check the public formula against the same numerical answer. Six attains the maximum at 2·3.
example : (R 6).charpoly.rootMultiplicity 1 = 3 := by
  have h : Finset.univ.sup (fun i : Fin 6 ↦ (i.val + 1).primeFactors.card) = 2 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i <;> norm_num [Nat.primeFactors]
    · apply Finset.le_sup_of_le (b := (5 : Fin 6)) (Finset.mem_univ _)
      norm_num [Nat.primeFactors]
  rw [rootMultiplicity_one (by decide : 2 ≤ 6), h]

-- One entry pattern serves for `XI - R` and `R - I`. Off the diagonal and border, only
-- columns six and ten have nonzero entries.
private def tenPattern {α : Type*} [Zero α] (d e : α) : Matrix (Fin 10) (Fin 10) α :=
  !![d, e, e, e, e, e, e, e, e, e;
     e, d, 0, 0, 0, e, 0, 0, 0, e;
     e, 0, d, 0, 0, e, 0, 0, 0, 0;
     e, 0, 0, d, 0, 0, 0, 0, 0, 0;
     e, 0, 0, 0, d, 0, 0, 0, 0, e;
     e, 0, 0, 0, 0, d, 0, 0, 0, 0;
     e, 0, 0, 0, 0, 0, d, 0, 0, 0;
     e, 0, 0, 0, 0, 0, 0, d, 0, 0;
     e, 0, 0, 0, 0, 0, 0, 0, d, 0;
     e, 0, 0, 0, 0, 0, 0, 0, 0, d]

private theorem det_tenPattern (t : ℚ[X]) :
    (tenPattern t (-1)).det = (t ^ 3 - 9 * t - 4) * t ^ 7 := by
  rw [tenPattern]
  eval_det
  ring

private theorem shifted_rank_ten : (R 10 - 1).rank = 4 := by
  have h : R 10 - 1 = tenPattern 0 1 := by
    ext i j : 1
    rw [Matrix.sub_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp +decide [tenPattern, unitaryDivisorRedheffer]
  rw [h, tenPattern]
  eval_rank

private theorem multiplicities_ten : (R 10).charpoly.rootMultiplicity 1 = 7 ∧
    Module.finrank ℚ (Module.End.eigenspace (R 10).toLin' 1) = 6 := by
  constructor
  · apply multiplicity_of_factor (q := (X - 1) ^ 3 - 9 * (X - 1) - 4)
    · have h : (R 10).charmatrix = tenPattern (X - 1) (-1) := by
        ext i j : 1
        fin_cases i <;> fin_cases j <;> simp +decide [tenPattern, unitaryDivisorRedheffer]
      rw [charpoly, h, det_tenPattern]
    · norm_num
  · have hd := (R 10 - 1).toLin'.finrank_range_add_finrank_ker
    change (R 10 - 1).rank + Module.finrank ℚ (R 10 - 1).toLin'.ker = _ at hd
    rw [shifted_rank_ten, map_sub, Matrix.toLin'_one, Module.finrank_fin_fun] at hd
    rw [Module.End.eigenspace_def, one_smul]
    change Module.finrank ℚ ((R 10).toLin' - LinearMap.id).ker = 6
    omega

-- Negative control: replacing algebraic multiplicity by eigenspace dimension is false.
private theorem algebraic_ne_geometric_ten : (R 10).charpoly.rootMultiplicity 1 ≠
    Module.finrank ℚ (Module.End.eigenspace (R 10).toLin' 1) := by
  rw [multiplicities_ten.1, multiplicities_ten.2]
  decide

end Matrix.UnitaryRedheffer.Test
