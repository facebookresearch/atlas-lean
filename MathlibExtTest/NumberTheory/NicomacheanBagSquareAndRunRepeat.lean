/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.NicomacheanBagSquareAndRunRepeat

/-! # Tests for `MathlibExt.NumberTheory.NicomacheanBagSquareAndRunRepeat` -/

namespace MathlibExtTest.NumberTheory.NicomacheanBagSquareAndRunRepeat

open Filter Topology PowerSeries MetaMathlibExt

-- Positive test: the second differences of `ρ` and `t` have difference tending to `0`.
example :
    let t : ℕ → ℝ := fun m => (3 * ((m : ℝ) ^ 2 - 6 * m - 3) +
      Real.sqrt (3 * ((m : ℝ) - 1) ^ 2 * (35 * (m : ℝ) ^ 2 + 34 * m + 11))) / 24
    let ρ : ℕ → ℝ := fun m => sSup {x : ℝ | nicomacheanNu
      (((List.range' 1 m).flatMap fun i => (List.range' 1 m).map fun j => ((i * j : ℕ) : ℝ)).map
        (· + x)) = 0}
    Tendsto (fun m => (ρ (m + 2) - 2 * ρ (m + 1) + ρ m) -
      (t (m + 2) - 2 * t (m + 1) + t m)) atTop (𝓝 0) := by
  intro t ρ
  rcases nicomachean_bagSquare_root_secondDifference_tendsto with ⟨ht, _, hρ⟩
  simpa using hρ.sub ht

-- Edge-case test: at `m = 1`, `ρ 1 = 0` whereas `t 1 = -1`, so `ρ` matches `t` only eventually.
example :
    let t : ℕ → ℝ := fun m => (3 * ((m : ℝ) ^ 2 - 6 * m - 3) +
      Real.sqrt (3 * ((m : ℝ) - 1) ^ 2 * (35 * (m : ℝ) ^ 2 + 34 * m + 11))) / 24
    let ρ : ℕ → ℝ := fun m => sSup {x : ℝ | nicomacheanNu
      (((List.range' 1 m).flatMap fun i => (List.range' 1 m).map fun j => ((i * j : ℕ) : ℝ)).map
        (· + x)) = 0}
    ρ 1 = 0 ∧ t 1 = -1 ∧ ρ 1 ≠ t 1 := by
  intro t ρ
  have ht1 : t 1 = -1 := by
    dsimp [t]
    norm_num
  have hlist (x : ℝ) :
      ((List.range' 1 1).flatMap fun i => (List.range' 1 1).map fun j => ((i * j : ℕ) : ℝ)).map
        (· + x) = [1 + x] := by
    simp [List.range']
  have hρ1 : ρ 1 = 0 := by
    refine IsGreatest.csSup_eq ⟨?_, ?_⟩
    · show nicomacheanNu _ = 0
      rw [hlist, nicomacheanNu]
      norm_num
    · intro x hx
      change nicomacheanNu _ = 0 at hx
      rw [hlist, nicomacheanNu] at hx
      simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil] at hx
      have hfac : -(1 + x) ^ 2 * x = 0 := by linear_combination hx
      rcases mul_eq_zero.mp hfac with h1 | rfl
      · have hsq : (1 + x) ^ 2 = 0 := by linarith
        have hlin : 1 + x = 0 := sq_eq_zero_iff.mp hsq
        linarith
      · exact le_rfl
  refine ⟨hρ1, ht1, ?_⟩
  linarith

-- Positive test: extract `J 0 = 2`, `M 0 = 6`, and zero defect from the generating functions.
example :
    let P : ℕ → Prop := fun j => 0 < j ∧ ∃ m : ℤ, 0 < m ∧
      nicomacheanNu ((List.range' 1 (j + 1)).map (fun i : ℕ => (i : ℤ)) ++
        List.replicate (2 * j) m) = 0
    let J : ℕ → ℕ := Nat.nth P
    let M : ℕ → ℕ := fun k => J k + Nat.sqrt (2 * J k ^ 2 + 3 * J k + 2)
    J 0 = 2 ∧ M 0 = 6 ∧
      nicomacheanNu ((List.range' 1 (J 0 + 1)).map (fun i : ℕ => (i : ℤ)) ++
        List.replicate (2 * J 0) (M 0 : ℤ)) = 0 := by
  intro P J M
  rcases nicomachean_run_repeat_generatingFunctions with ⟨hnu, hGFJ, hGFM⟩
  let FJ : PowerSeries ℤ := PowerSeries.mk fun k => (J k : ℤ)
  have hJ0_eq : (PowerSeries.coeff 0)
      ((X - 1) * (1 - 6 * X + X ^ 2) * (1 + 6 * X + X ^ 2) * FJ) =
      (PowerSeries.coeff 0) (X ^ 4 + X ^ 3 - 19 * X ^ 2 - 5 * X - 2) :=
    congrArg (PowerSeries.coeff 0) hGFJ
  have hlhsJ : (X - 1) * (1 - 6 * X + X ^ 2) * (1 + 6 * X + X ^ 2) * FJ =
      -FJ + X ^ 1 * FJ + 34 * (X ^ 2 * FJ) - 34 * (X ^ 3 * FJ) - X ^ 4 * FJ + X ^ 5 * FJ := by
    ring
  have hrhsJ : (X ^ 4 + X ^ 3 - 19 * X ^ 2 - 5 * X - 2 : PowerSeries ℤ) =
      X ^ 4 + X ^ 3 - 19 * X ^ 2 - 5 * X - 2 * 1 := by
    ring
  rw [hlhsJ, hrhsJ] at hJ0_eq
  simp only [map_add, map_sub, map_neg, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, PowerSeries.coeff_X, PowerSeries.coeff_one] at
    hJ0_eq
  norm_num at hJ0_eq
  simp only [ite_true, ite_false, mul_zero, add_zero, sub_zero, mul_one] at hJ0_eq
  have hJ0 : J 0 = 2 := by omega
  let FM : PowerSeries ℤ := PowerSeries.mk fun k => (M k : ℤ)
  have hM0_eq : (PowerSeries.coeff 0)
      ((1 - X) * (1 - 6 * X + X ^ 2) * (1 + 6 * X + X ^ 2) * FM) =
      (PowerSeries.coeff 0) (6 * (1 + X) ^ 2) :=
    congrArg (PowerSeries.coeff 0) hGFM
  have hlhsM : (1 - X) * (1 - 6 * X + X ^ 2) * (1 + 6 * X + X ^ 2) * FM =
      FM - X ^ 1 * FM - 34 * (X ^ 2 * FM) + 34 * (X ^ 3 * FM) + X ^ 4 * FM - X ^ 5 * FM := by
    ring
  have hrhsM : (6 * (1 + X) ^ 2 : PowerSeries ℤ) = 6 * 1 + 12 * X + 6 * X ^ 2 := by ring
  rw [hlhsM, hrhsM] at hM0_eq
  simp only [map_add, map_sub, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, PowerSeries.coeff_X, PowerSeries.coeff_one] at
    hM0_eq
  norm_num at hM0_eq
  simp only [ite_true, ite_false, mul_zero, add_zero, sub_zero, mul_one] at hM0_eq
  have hM0 : M 0 = 6 := by omega
  exact ⟨hJ0, hM0, hnu 0⟩

-- Negative test: `j = 1` is not admissible for run-and-repeat Nicomachean sequences.
example :
    ¬ (0 < 1 ∧ ∃ m : ℤ, 0 < m ∧
      nicomacheanNu ((List.range' 1 (1 + 1)).map (fun i : ℕ => (i : ℤ)) ++
        List.replicate (2 * 1) m) = 0) := by
  rintro ⟨_, m, hm, hnu⟩
  have hlist : (List.range' 1 (1 + 1)).map (fun i : ℕ => (i : ℤ)) ++
      List.replicate (2 * 1) m = [1, 2, m, m] := by
    simp [List.range', List.replicate]
  rw [hlist, nicomacheanNu] at hnu
  simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil] at hnu
  have hfac : -2 * m * ((m - 1) ^ 2 - 7) = 0 := by linear_combination hnu
  have hm_ne : -2 * m ≠ 0 := by omega
  have hsq : (m - 1) ^ 2 = 7 := by
    have hzero := (mul_eq_zero.mp hfac).resolve_left hm_ne
    linarith
  have hsplit : m ≤ 3 ∨ 4 ≤ m := by omega
  rcases hsplit with hle | hge <;> nlinarith

end MathlibExtTest.NumberTheory.NicomacheanBagSquareAndRunRepeat
