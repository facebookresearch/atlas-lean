/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Perm.IntegralConvolution
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-!
# Binary signed convolution

The four binary labelings give three identity terms and one negative transposition term.
The parameter sign at two reverses both coefficients. The sixteen quaternary labelings
give ten identity terms and six negative transposition terms, checking the parameter-sign
composition independently. Empty words and empty alphabets exercise the two zero boundaries.
-/

noncomputable section

namespace BinaryConvolutionTests

open Equiv.Perm
open scoped BigOperators

private theorem binary_sort (a b : Fin 2) :
    Tuple.sort ![a, b] = if a ≤ b then 1 else Equiv.swap (0 : Fin 2) 1 := by
  fin_cases a <;> fin_cases b
  all_goals
    apply Eq.symm
    apply Tuple.eq_sort_iff.mpr
    constructor
    · decide
    · unfold IsStable
      decide

private theorem binary_convolution :
    integralConvolutionElement ℤ 2 2 =
      MonoidAlgebra.single 1 3 + MonoidAlgebra.single (Equiv.swap (0 : Fin 2) 1) (-1) := by
  classical
  calc
    integralConvolutionElement ℤ 2 2 =
        ∑ z : Fin 2 × Fin 2,
          MonoidAlgebra.single (Tuple.sort ![z.1, z.2])
            ((Tuple.sort ![z.1, z.2]).sign : ℤ) := by
      exact ((finTwoArrowEquiv (Fin 2)).symm.sum_comp
        (fun f : Fin 2 → Fin 2 =>
          MonoidAlgebra.single (Tuple.sort f) ((Tuple.sort f).sign : ℤ))).symm
    _ = _ := by
      ext σ
      have ht : Equiv.swap (0 : Fin 2) 1 ≠ (1 : Equiv.Perm (Fin 2)) := by
        intro h
        have e := congrArg (fun π : Equiv.Perm (Fin 2) => π 0) h
        change (1 : Fin 2) = 0 at e
        exact (by decide : (1 : Fin 2) ≠ 0) e
      by_cases hi : σ = 1
      · subst σ
        simp [Fintype.sum_prod_type, Fin.sum_univ_two, binary_sort,
          Finsupp.single_apply, ht, Ne.symm ht]
      · by_cases hs : σ = Equiv.swap (0 : Fin 2) 1
        · subst σ
          simp [Fintype.sum_prod_type, Fin.sum_univ_two, binary_sort,
            Finsupp.single_apply, ht, Ne.symm ht]
        · simp [Fintype.sum_prod_type, Fin.sum_univ_two, binary_sort,
            Finsupp.single_apply, hi, hs, Ne.symm hi, Ne.symm hs]

private theorem quaternary_sort (a b : Fin 4) :
    Tuple.sort ![a, b] = if a ≤ b then 1 else Equiv.swap (0 : Fin 2) 1 := by
  fin_cases a <;> fin_cases b
  all_goals
    apply Eq.symm
    apply Tuple.eq_sort_iff.mpr
    refine ⟨by decide, ?_⟩
    unfold IsStable
    decide

private theorem quaternary_convolution :
    integralConvolutionElement ℤ 2 4 =
      MonoidAlgebra.single 1 10 + MonoidAlgebra.single (Equiv.swap (0 : Fin 2) 1) (-6) := by
  classical
  calc
    integralConvolutionElement ℤ 2 4 =
        ∑ z : Fin 4 × Fin 4,
          MonoidAlgebra.single (Tuple.sort ![z.1, z.2])
            ((Tuple.sort ![z.1, z.2]).sign : ℤ) := by
      exact ((finTwoArrowEquiv (Fin 4)).symm.sum_comp
        (fun f : Fin 2 → Fin 4 =>
          MonoidAlgebra.single (Tuple.sort f) ((Tuple.sort f).sign : ℤ))).symm
    _ = _ := by
      ext σ
      have ht : Equiv.swap (0 : Fin 2) 1 ≠ (1 : Equiv.Perm (Fin 2)) := by
        intro h
        have e := congrArg (fun π : Equiv.Perm (Fin 2) => π 0) h
        change (1 : Fin 2) = 0 at e
        exact (by decide : (1 : Fin 2) ≠ 0) e
      by_cases hi : σ = 1
      · subst σ
        norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, quaternary_sort,
          Finsupp.single_apply, ht, Ne.symm ht]
      · by_cases hs : σ = Equiv.swap (0 : Fin 2) 1
        · subst σ
          norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, quaternary_sort,
            Finsupp.single_apply, ht, Ne.symm ht]
        · norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, quaternary_sort,
            Finsupp.single_apply, hi, hs, Ne.symm hi, Ne.symm hs]

example : (integralConvolutionElement ℤ 2 2).coeff 1 = 3 ∧
    (integralConvolutionElement ℤ 2 2).coeff (Equiv.swap (0 : Fin 2) 1) = -1 := by
  rw [binary_convolution]
  constructor <;> norm_num [Finsupp.single_apply]

example : (parameterSignedConvolutionElement ℤ 2 2).coeff 1 = -3 ∧
    (parameterSignedConvolutionElement ℤ 2 2).coeff (Equiv.swap (0 : Fin 2) 1) = 1 := by
  simp only [parameterSignedConvolutionElement, binary_convolution]
  constructor <;> norm_num [MonoidAlgebra.coeff_smul_apply, Finsupp.single_apply]

example : (integralConvolutionElement ℤ 2 2 * integralConvolutionElement ℤ 2 2).coeff
    (Equiv.swap (0 : Fin 2) 1) = -6 := by
  rw [binary_convolution]
  norm_num [mul_add, add_mul, MonoidAlgebra.single_mul_single, Finsupp.single_apply]

example : parameterSignedConvolutionElement ℤ 2 2 *
    parameterSignedConvolutionElement ℤ 2 2 = -parameterSignedConvolutionElement ℤ 2 4 := by
  simp only [parameterSignedConvolutionElement, binary_convolution, quaternary_convolution]
  ext σ
  norm_num [smul_add, mul_add, add_mul, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.smul_single, MonoidAlgebra.coeff_smul_apply, Finsupp.single_apply] <;>
    split_ifs <;> norm_num

example : (integralConvolutionElement ℤ 2 2).coeff 1 = 3 ∧
    (integralConvolutionElement ℤ 2 2).coeff (Equiv.swap (0 : Fin 2) 1) = -1 := by
  have hi : descentNumber (1 : Equiv.Perm (Fin 2)) = 0 := by
    unfold descentNumber descentPositions
    decide
  have hs : descentNumber (Equiv.swap (0 : Fin 2) 1) = 1 := by
    unfold descentNumber descentPositions
    decide
  constructor
  · rw [integralConvolutionElement_coefficient_succ, hi]
    norm_num
  · rw [integralConvolutionElement_coefficient_succ, hs]
    norm_num

example : (integralConvolutionElement ℤ 3 3).coeff (Equiv.swap (0 : Fin 3) 2) = -1 ∧
    (integralConvolutionElement ℤ 3 2).coeff (Equiv.swap (0 : Fin 3) 2) = 0 := by
  have hd : descentNumber (Equiv.swap (0 : Fin 3) 2) = 2 := by
    unfold descentNumber descentPositions
    decide
  constructor
  · rw [integralConvolutionElement_coefficient_succ, hd]
    norm_num
  · rw [integralConvolutionElement_coefficient_succ, hd]
    norm_num

example (m : ℕ) : integralConvolutionElement ℤ 0 m = 1 := by
  classical
  let emptyLabel : Fin 0 → Fin m := Fin.elim0
  have hs : Tuple.sort emptyLabel = (1 : Equiv.Perm (Fin 0)) := by
    apply Equiv.ext
    intro i
    exact Fin.elim0 i
  unfold integralConvolutionElement
  calc
    _ = MonoidAlgebra.single (Tuple.sort emptyLabel)
        (((Tuple.sort emptyLabel).sign : ℤ) : ℤ) :=
      Fintype.sum_eq_single emptyLabel (fun f hf =>
        False.elim (hf (funext (fun i => Fin.elim0 i))))
    _ = 1 := by
      rw [hs]
      simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one,
        ← MonoidAlgebra.one_def]

example : integralConvolutionElement ℤ 3 0 = 0 := by
  classical
  haveI : IsEmpty (Fin 3 → Fin 0) := ⟨fun f => Fin.elim0 (f 0)⟩
  unfold integralConvolutionElement
  rw [Finset.univ_eq_empty, Finset.sum_empty]

example : parameterSignedConvolutionElement ℤ 0 0 = 1 := by
  rw [parameterSignedConvolutionElement_degree_zero]
  norm_num

example : parameterSignedConvolutionElement ℤ 3 0 = 0 := by
  exact parameterSignedConvolutionElement_zero_parameter ℤ 3 (by decide)

end BinaryConvolutionTests
