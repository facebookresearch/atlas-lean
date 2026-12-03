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

/-!
# Binary signed convolution

The four binary labelings give three identity terms and one negative transposition term.
The positive parameter two reverses both coefficients in the lambda element. Empty words
and empty alphabets exercise the two different zero boundaries.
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

example : (integralConvolutionElement ℤ 2 2).coeff 1 = 3 ∧
    (integralConvolutionElement ℤ 2 2).coeff (Equiv.swap (0 : Fin 2) 1) = -1 := by
  rw [binary_convolution]
  constructor <;> norm_num [Finsupp.single_apply]

example : (trueLambdaElement ℤ 2 2 (by decide)).coeff 1 = -3 ∧
    (trueLambdaElement ℤ 2 2 (by decide)).coeff (Equiv.swap (0 : Fin 2) 1) = 1 := by
  rw [trueLambdaElement, binary_convolution]
  constructor <;> norm_num [MonoidAlgebra.coeff_smul_apply, Finsupp.single_apply]

example : (integralConvolutionElement ℤ 2 2 * integralConvolutionElement ℤ 2 2).coeff
    (Equiv.swap (0 : Fin 2) 1) = -6 := by
  rw [binary_convolution]
  norm_num [mul_add, add_mul, MonoidAlgebra.single_mul_single, Finsupp.single_apply]

example : trueLambdaElement ℤ 2 2 (by decide) * trueLambdaElement ℤ 2 2 (by decide) =
    -trueLambdaElement ℤ 2 4 (by decide) := by
  simpa using trueLambdaElement_mul ℤ 2 2 2 (by decide) (by decide)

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

end BinaryConvolutionTests
