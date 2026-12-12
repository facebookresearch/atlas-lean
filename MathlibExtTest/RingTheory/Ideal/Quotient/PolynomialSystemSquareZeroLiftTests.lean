/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.Ideal.Quotient.PolynomialSystemSquareZeroLift
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Square-zero polynomial lifting over the integer dual numbers

The two equations `xy = 6` and `x² + y = 7` at `(2 + ε, 3)` have distinct nonzero
defects and are corrected to `(2, 3)`. The equation `x² + ε = 0` at `x = 0` modulo
`ε` has no lift.
-/

open MvPolynomial
open scoped DualNumber

noncomputable section

namespace PolynomialSystemSquareZeroLiftTest

private abbrev A := ℤ[ε]
private abbrev J := TrivSqZeroExt.kerIdeal ℤ ℤ
private abbrev Poly := MvPolynomial (Fin 2) A

private def F (j : Fin 2) : Poly := if j = 0 then X 0 * X 1 - C 6 else X 0 ^ 2 + X 1 - C 7
private def a (i : Fin 2) : A := if i = 0 then 2 + ε else 3
private def b (i : Fin 2) : A := if i = 0 then 2 else 3

private theorem eps_mem : (ε : A) ∈ J := by
  rw [TrivSqZeroExt.mem_kerIdeal_iff_inr]
  rfl

private theorem hsq : J ^ 2 = ⊥ := TrivSqZeroExt.kerIdeal_sq ℤ ℤ

private def d (i : Fin 2) : J := if i = 0 then ⟨-ε, J.neg_mem eps_mem⟩ else 0

private theorem a_add_d : (fun i ↦ a i + (d i : A)) = b := by
  funext i
  fin_cases i <;> simp [a, b, d]

private theorem value_before_zero : aeval a (F 0) = (3 : ℤ) • (ε : A) := by
  apply TrivSqZeroExt.ext <;>
    norm_num [F, a, DualNumber.snd_mul, pow_two, TrivSqZeroExt.fst_natCast,
      TrivSqZeroExt.snd_natCast]
  · change (2 : ℤ) * 3 - 6 = 0
    decide
  · change (2 : ℤ) * 0 + (0 * 3 + 3) - 0 = 3
    decide

private theorem value_before_one : aeval a (F 1) = (4 : ℤ) • (ε : A) := by
  apply TrivSqZeroExt.ext <;>
    norm_num [F, a, DualNumber.snd_mul, pow_two, TrivSqZeroExt.fst_natCast,
      TrivSqZeroExt.snd_natCast]
  · change (2 : ℤ) * 2 + 3 - 7 = 0
    decide
  · change (2 : ℤ) * (0 + 1) + (0 * 2 + 2) + 0 - 0 = 4
    decide

private theorem value_after (j : Fin 2) : aeval b (F j) = 0 := by
  fin_cases j <;> apply TrivSqZeroExt.ext <;>
    norm_num [F, b, DualNumber.snd_mul, pow_two, TrivSqZeroExt.fst_natCast,
      TrivSqZeroExt.snd_natCast]

example : (aeval a (F 0)).snd = 3 ∧ (aeval a (F 1)).snd = 4 ∧
    (∀ j, aeval (fun i ↦ a i + (d i : A)) (F j) = 0) := by
  rw [value_before_zero, value_before_one, a_add_d]
  exact ⟨rfl, rfl, value_after⟩

private theorem hmod (j : Fin 2) : Ideal.Quotient.mk J (aeval a (F j)) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  fin_cases j
  · change aeval a (F 0) ∈ J
    rw [value_before_zero, TrivSqZeroExt.mem_kerIdeal_iff_inr]
    rfl
  · change aeval a (F 1) ∈ J
    rw [value_before_one, TrivSqZeroExt.mem_kerIdeal_iff_inr]
    rfl

example : -squareZeroDefect J F a hmod ∈ (squareZeroJacobian J F a).range := by
  apply (exists_solution_lift_iff_neg_defect_mem_range J hsq F a hmod).mp
  refine ⟨b, ?_, value_after⟩
  intro i
  rw [← a_add_d]
  simp only [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (d i).property, add_zero]

private def bad (_ : Unit) : Poly := X 0 ^ 2 + C ε
private def aBad (i : Fin 2) : A := if i = 0 then 0 else 3

private theorem badMod (j : Unit) : Ideal.Quotient.mk J (aeval aBad (bad j)) = 0 := by
  simpa [bad, aBad] using Ideal.Quotient.eq_zero_iff_mem.mpr eps_mem

example : -squareZeroDefect J bad aBad badMod ∉ (squareZeroJacobian J bad aBad).range := by
  intro h
  obtain ⟨u, hu, huF⟩ := (exists_solution_lift_iff_neg_defect_mem_range J hsq bad aBad badMod).mpr h
  have hmem : u 0 ∈ J := by
    have h₀ := Ideal.Quotient.eq.mp (hu 0)
    simpa [aBad] using h₀
  have hzero : u 0 ^ 2 = 0 := by
    have hm := Ideal.mul_mem_mul hmem hmem
    rw [← pow_two, hsq, Ideal.mem_bot] at hm
    simpa only [pow_two] using hm
  have hbad := huF ()
  simp only [bad, map_add, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply, hzero, zero_add] at hbad
  exact one_ne_zero (show (1 : ℤ) = 0 from congrArg TrivSqZeroExt.snd hbad)

end PolynomialSystemSquareZeroLiftTest
