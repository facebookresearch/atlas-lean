/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RobustHadamardRays
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Ring

/-!
# Tests for robust Hadamard rays

A real skew Hadamard matrix and the Walsh matrix have the same global Gram matrix, but their
counter-endpoint lifts behave differently. A two-dimensional example tests the nonreal phases.
-/

open Matrix Matrix.RobustHadamard

namespace RobustRay.Four

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private def skew : Mat 4 := !![1, 1, 1, 1; -1, 1, -1, 1; -1, 1, 1, -1; -1, -1, 1, 1]

private def walsh : Mat 4 := !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1]

private lemma hadamard_four_of_signs {H : Mat 4} (h : ∀ i j, H i j = 1 ∨ H i j = -1)
    (hmul : H * Hᴴ = (4 : ℂ) • (1 : Mat 4)) : H.IsHadamard := by
  apply IsHadamard.of_mul_conjTranspose
  · intro i j
    rcases h i j with h | h <;> simp [h, Unitary.mem_iff]
  · simpa using hmul
  · exact IsRegular.of_ne_zero (by norm_num)

private lemma skew_sign (i j : Fin 4) : skew i j = 1 ∨ skew i j = -1 := by
  fin_cases i <;> fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma skew_block_isHadamard (s : ℂ) (hs : s = 1 ∨ s = -1) :
    (!![1, s; -s, 1] : Mat 2).IsHadamard := by
  apply IsHadamard.of_mul_conjTranspose
  · intro i j
    rcases hs with rfl | rfl <;> fin_cases i <;> fin_cases j <;> simp [Unitary.mem_iff]
  · ext i j
    rcases hs with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · exact IsRegular.of_ne_zero (by norm_num)

-- Each ordered principal block has the form [1, s; -s, 1], where s is a sign.
private lemma skew_robust : skew.IsRobustHadamard := by
  constructor
  · apply hadamard_four_of_signs skew_sign
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_four, skew, Matrix.one_apply]
  · intro i j hij
    have diag (k : Fin 4) : skew k k = 1 := by fin_cases k <;> rfl
    have opp : skew j i = -skew i j := by
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | norm_num [skew]
    have hb : skew.submatrix ![i, j] ![i, j] = !![1, skew i j; -skew i j, 1] := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.submatrix_apply, diag, opp]
    rw [hb]
    exact skew_block_isHadamard _ (skew_sign i j)

private def cycle : Equiv.Perm (Fin 4) := (Equiv.swap 1 2).trans (Equiv.swap 0 1)

private lemma cycle_orientation : cycle 0 = 1 ∧ cycle 1 = 2 ∧ cycle 2 = 0 ∧ cycle.symm 0 = 2 := by
  decide

-- Exercise both conclusions of the public theorem at its lower endpoint.
private lemma skew_counter :
    rayLift skew cycle (-1 / 3) ∈ Matrix.unitaryGroup (Fin 4) ℂ ∧
    ∀ i j, ‖rayLift skew cycle (-1 / 3) i j‖ ^ 2 = if cycle i = j then 0 else 1 / 3 := by
  obtain ⟨U, hU, h⟩ := unitary_lift (α := -1 / 3) (by decide) skew_robust cycle
    (by norm_num) (by norm_num)
  refine ⟨hU ▸ U.property, fun i j => ?_⟩
  rw [← hU, h, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_eq, Matrix.submatrix_apply,
    id_eq, Matrix.one_apply]
  by_cases hij : cycle i = j <;> norm_num [cycle.eq_symm_apply, hij]

-- Using the inverse permutation would interchange the two values in each row tested here.
example :
    ‖rayLift skew cycle (-1 / 3) 0 1‖ ^ 2 = 0 ∧
    ‖rayLift skew cycle (-1 / 3) 0 2‖ ^ 2 = 1 / 3 ∧
    ‖rayLift skew cycle (-1 / 3) 1 2‖ ^ 2 = 0 ∧
    ‖rayLift skew cycle (-1 / 3) 1 0‖ ^ 2 = 1 / 3 := by
  simp only [skew_counter.2, cycle_orientation.1, cycle_orientation.2.1]
  norm_num

private lemma walsh_isHadamard : walsh.IsHadamard := by
  apply hadamard_four_of_signs
  · intro i j
    fin_cases i <;> fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_four, walsh, Matrix.one_apply]

-- In the {0, 3} principal block both rows are [1, 1].
private lemma walsh_not_robust : ¬ walsh.IsRobustHadamard := by
  intro h
  have e := congrFun (congrFun (h.2 0 3 (by decide)).mul_conjTranspose 0) 1
  rw [Matrix.mul_apply, Fin.sum_univ_two] at e
  simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply] at e
  norm_num [walsh, Matrix.one_apply] at e

example : walsh.IsHadamard ∧ ¬ walsh.IsRobustHadamard := ⟨walsh_isHadamard, walsh_not_robust⟩

private lemma walsh_counter_form (σ : Equiv.Perm (Fin 4)) :
    rayLift walsh σ (-1 / 3) =
      ((Real.sqrt (1 / 3) : ℂ) • (walsh - diagonal walsh.diag)) * σ.permMatrix ℂ := by
  norm_num [rayLift]

private lemma walsh_scaled_gram (t : ℝ) :
    let U := (t : ℂ) • (walsh - diagonal walsh.diag)
    (U * Uᴴ) 0 3 = -2 * (t : ℂ) ^ 2 := by
  dsimp only
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  norm_num [walsh, Matrix.diag, Matrix.diagonal_apply]
  ring

-- The numeric obstruction is to this construction, not to the squared-modulus pattern.
private lemma walsh_counter_gram_zero_three :
    let U := rayLift walsh 1 (-1 / 3)
    (U * Uᴴ) 0 3 = -2 / 3 := by
  dsimp only
  rw [walsh_counter_form, Matrix.permMatrix_one, Matrix.mul_one, walsh_scaled_gram,
    ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma walsh_counter_not_unitary (σ : Equiv.Perm (Fin 4)) :
    rayLift walsh σ (-1 / 3) ∉ Matrix.unitaryGroup (Fin 4) ℂ := by
  intro h
  rw [walsh_counter_form, Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv] at h
  have hbase := (Matrix.submatrix_equiv_mem_unitary (e₁ := Equiv.refl _) (e₂ := σ.symm)).mp h
  have hI : rayLift walsh 1 (-1 / 3) ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    simpa [walsh_counter_form] using hbase
  have e := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hI) 0) 3
  rw [Matrix.star_eq_conjTranspose, walsh_counter_gram_zero_three] at e
  norm_num [Matrix.one_apply] at e

-- Nonreal phases: the off-diagonal amplitude of the unpermuted lift is imaginary.
private noncomputable def phase : Mat 2 := !![1, Complex.I; Complex.I, 1]

private lemma phase_robust : phase.IsRobustHadamard := by
  have h : phase.IsHadamard := by
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [phase, Unitary.mem_iff, Complex.star_def]
    all_goals
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        norm_num [phase, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Complex.star_def]
  refine ⟨h, fun i j hij => ?_⟩
  have heq : phase.submatrix ![i, j] ![i, j] = phase := by
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals
      ext r s
      fin_cases r <;> fin_cases s <;> rfl
  rwa [heq]

private lemma phase_formula (α : ℝ) :
    let b := (1 - α) / 2
    rayLift phase 1 α =
      !![(Real.sqrt (α + b) : ℂ), (Real.sqrt b : ℂ) * Complex.I;
        (Real.sqrt b : ℂ) * Complex.I, (Real.sqrt (α + b) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rayLift, phase, Matrix.diag]

private noncomputable def halfWitness : Mat 2 :=
  !![1 / 2, ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I;
    ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I, 1 / 2]

private lemma phase_half : rayLift phase 1 (-(1 / 2)) = halfWitness := by
  rw [phase_formula]
  norm_num [halfWitness, Real.sqrt_div]

-- The public theorem gives this particular nonreal witness, whose probabilities we check directly.
example : halfWitness ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    ∀ i j, Complex.normSq (halfWitness i j) = if i = j then 1 / 4 else 3 / 4 := by
  obtain ⟨U, hU, _⟩ := unitary_lift (α := -(1 / 2)) (by decide) phase_robust 1
    (by norm_num) (by norm_num)
  refine ⟨(hU.trans phase_half) ▸ U.property, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [halfWitness, Complex.normSq_mul, Complex.normSq_ofReal]

example : rayLift phase 1 1 = 1 := by
  rw [phase_formula]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]

example : rayLift phase 1 0 = (Real.sqrt (1 / 2) : ℂ) • phase := by
  rw [phase_formula]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [phase]

example : rayLift phase 1 (-1) = !![0, Complex.I; Complex.I, 0] := by
  rw [phase_formula]
  norm_num

-- Below the lower endpoint even a nonunitary matrix cannot realize the requested pattern.
private lemma no_pattern_below_neg_one {α : ℝ} (hα : α < -1) :
    ¬ ∃ U : Mat 2, ∀ i j, ‖U i j‖ ^ 2 =
      α * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j + (1 - α) / 2 := by
  rintro ⟨U, hU⟩
  have e := hU 0 0
  norm_num at e
  linarith [sq_nonneg ‖U 0 0‖]

end RobustRay.Four
