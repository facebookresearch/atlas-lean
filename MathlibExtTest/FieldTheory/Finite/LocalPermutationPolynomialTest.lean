/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.ZMod
import MathlibExt.FieldTheory.Finite.LocalPermutationPolynomial

/-!
# Examples for local permutation polynomials over finite fields
-/

-- The first permitted field size, in two variables.
private theorem existsInTwoVariables : ∃ f : MvPolynomial (Fin 2) (ZMod 5),
    (∀ i, f.degreeOf i < 5) ∧
    (∀ (i : Fin 2) (a : Fin 2 → ZMod 5),
      Function.Bijective (fun x => MvPolynomial.eval (Function.update a i x) f)) ∧
    f.totalDegree = 6 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  simpa using MvPolynomial.exists_local_permutation_polynomial_totalDegree_eq_mul_sub_two
    5 1 5 2 (ZMod 5) (by decide) (by decide) rfl (by decide) (ZMod.card 5) (by decide)

-- With one variable, the coordinate slice is ordinary univariate evaluation.
private theorem existsInOneVariable : ∃ f : MvPolynomial (Fin 1) (ZMod 5),
    Function.Bijective (fun x => MvPolynomial.eval (fun _ => x) f) ∧
    f.totalDegree = 3 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨f, _, hbij, hdeg⟩ :=
    MvPolynomial.exists_local_permutation_polynomial_totalDegree_eq_mul_sub_two
      5 1 5 1 (ZMod 5) (by decide) (by decide) rfl (by decide) (ZMod.card 5) (by decide)
  have hupdate (x : ZMod 5) : Function.update (fun _ : Fin 1 => (0 : ZMod 5)) 0 x =
      fun _ => x := by
    funext i
    rw [Fin.eq_zero i, Function.update_self]
  exact ⟨f, by simpa only [hupdate] using hbij 0 (fun _ => 0), hdeg⟩

-- Standalone example at field size two, where the target degree is zero.
private theorem noDegreeZeroPermutation : ¬ ∃ f : MvPolynomial (Fin 1) (ZMod 2),
    Function.Bijective (fun x => MvPolynomial.eval (fun _ => x) f) ∧
    f.totalDegree = 1 * (2 - 2) := by
  rintro ⟨f, hbij, hdeg⟩
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg] at hbij
  exact (show (0 : ZMod 2) ≠ 1 by decide) (hbij.injective (by simp))
