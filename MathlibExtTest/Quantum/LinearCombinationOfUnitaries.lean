/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Quantum.LinearCombinationOfUnitaries
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for unequal LCU weights, padded SELECT, and complex preparation pairs -/

open MathlibExt.Quantum.LCU MathlibExt.Quantum.BlockEncoding
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace MathlibExtTest.Quantum.LCU

private noncomputable def phase (z : ℂ) (hz : star z * z = 1) : Matrix.unitaryGroup (Fin 1) ℂ :=
  ⟨z • (1 : Matrix (Fin 1) (Fin 1) ℂ), Matrix.mem_unitaryGroup_iff'.mpr (by
    ext i j
    fin_cases i
    fin_cases j
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply] using hz)⟩

private noncomputable def negative : Matrix.unitaryGroup (Fin 1) ℂ := phase (-1) (by simp)

private noncomputable def imaginary : Matrix.unitaryGroup (Fin 1) ℂ :=
  phase Complex.I (by simp)

private noncomputable def weighted : Decomposition (Fin 1) 3 where
  size_pos := by decide
  weight j := if j = 0 then 1 else 4
  weight_pos j := by split <;> norm_num
  term j := if j = 1 then negative else imaginary

private theorem weighted_scale : weighted.scale = 9 := by
  norm_num [Decomposition.scale, weighted, Fin.sum_univ_three]

-- The register contains four positions, but only the first three carry amplitude.
example : weighted.amplitude (3 : Register 2) = 0 := by
  unfold Decomposition.amplitude
  exact dite_eq_right (by decide)

-- At index 1 the amplitude is 2/3, not its square 4/9 or a uniform amplitude.
example : weighted.amplitude (1 : Register 2) = Complex.ofReal (2 / 3) := by
  rw [Decomposition.amplitude, dite_eq_left (by decide), weighted_scale]
  congr 1
  rw [show weighted.weight ⟨(1 : Register 2).val, by decide⟩ = 4 by norm_num [weighted]]
  rw [show (4 : ℝ) / 9 = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

-- SELECT preserves the active label, uses the specified phase, and pads with identity.
example : weighted.select ((1 : Register 2), 0) (1, 0) = -1 := by
  rw [weighted.select_apply]
  norm_num [Decomposition.paddedTerm, weighted, negative, phase]

example : weighted.select ((0 : Register 2), 0) (1, 0) = 0 := by
  rw [weighted.select_apply]
  exact ite_eq_right (by decide)

example : weighted.select ((3 : Register 2), 0) (3, 0) = 1 := by
  rw [weighted.select_apply]
  norm_num [Decomposition.paddedTerm]

-- The identity cannot implement the active term at index 1, which is minus the identity.
example : ¬ weighted.IsSelect (b := 2) 1 := by
  rintro ⟨h, hS⟩
  have h₁ := hS 1 (Fin.castLE h 1) 0 0
  norm_num [weighted, negative, phase] at h₁

private noncomputable def extended : Decomposition (Fin 1) 4 where
  size_pos := by decide
  weight _ := 1
  weight_pos _ := by norm_num
  term a := if h : a.val < 3 then weighted.term ⟨a.val, h⟩ else negative

private noncomputable def alternateSelect : Matrix.unitaryGroup (Register 2 × Fin 1) ℂ :=
  ⟨extended.select (b := 2), extended.select_mem_unitaryGroup⟩

-- This is a SELECT oracle for the original three terms, although its fourth block is -1.
example : weighted.IsSelect alternateSelect := by
  refine ⟨by decide, fun j a u v ↦ ?_⟩
  change extended.select (a, u) (Fin.castLE (by decide : 3 ≤ 4) j, v) = _
  rw [extended.select_apply]
  split_ifs with h
  · subst a
    have hj : j.val < 4 := Nat.lt_trans j.isLt (by decide)
    simp only [Decomposition.paddedTerm, Fin.val_castLE, dite_eq_left hj, extended,
      dite_eq_left j.isLt, Fin.eta]
  · rfl

example : alternateSelect.val ((3 : Register 2), 0) (3, 0) = -1 := by
  change extended.select ((3 : Register 2), 0) (3, 0) = -1
  rw [extended.select_apply]
  norm_num [Decomposition.paddedTerm, extended, negative, phase]

-- A complex pair requires a conjugate on the LEFT amplitude. A zero error is possible
-- for the coefficient -2i, whereas an unconjugated product would give +2i.
example : IsStatePreparationPair (b := 0) (fun _ : Fin 1 ↦ -2 * Complex.I) 2 0 imaginary 1 := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · norm_num [Fin.sum_univ_one, norm_mul]
  · norm_num [Fin.sum_univ_one, imaginary, phase, Complex.star_def]
  · intro a ha
    fin_cases a
    exact (by decide : ¬ 1 ≤ 0) ha |>.elim

private noncomputable def swapBasis : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of (fun i j ↦ if i ≠ j then 1 else 0), Matrix.mem_unitaryGroup_iff'.mpr (by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.one_apply])⟩

-- All the amplitude is in the padding index, so an active-only error check would accept.
example : ¬ IsStatePreparationPair (b := 1) (fun _ : Fin 1 ↦ 0) 1 0 swapBasis swapBasis := by
  rintro ⟨_, _, _, hpad⟩
  have h := hpad (1 : Register 1) (by decide)
  norm_num [swapBasis] at h

private noncomputable def singleton : Decomposition (Fin 1) 1 where
  size_pos := by decide
  weight _ := 7
  weight_pos _ := by norm_num
  term _ := imaginary

-- One term needs no ancilla qubits, but the coefficient still sets the block scale.
example : IsBlockEncoding ((7 : ℂ) • imaginary.val) 7 0 (0 : Register 0)
    (singleton.preparedSelect (1 : Matrix.unitaryGroup (Register 0) ℂ) 1) := by
  have hP : singleton.IsPrepare (b := 0) 1 := by
    refine ⟨by decide, ?_⟩
    intro a
    fin_cases a
    norm_num [Decomposition.amplitude, Decomposition.scale, singleton, Fin.sum_univ_one]
  simpa [Decomposition.target, Decomposition.scale, singleton, Fin.sum_univ_one] using
    singleton.isBlockEncoding_preparedSelect 1 hP

end MathlibExtTest.Quantum.LCU
