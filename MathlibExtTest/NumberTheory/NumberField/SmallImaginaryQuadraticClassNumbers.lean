/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.SmallImaginaryQuadraticClassNumbers
import Mathlib.FieldTheory.KummerPolynomial

open NumberField Polynomial

-- Instantiate the degree and root hypotheses in a concrete quotient field.
private noncomputable abbrev f : ℚ[X] := X ^ 2 - C (-47)

private instance : Fact (Irreducible f) :=
  ⟨irreducible_X_pow_sub_C_of_prime Nat.prime_two fun q ↦ by nlinarith [sq_nonneg q]⟩

example : classNumber (AdjoinRoot f) = 5 := by
  apply classNumber_eq_five_of_sq_eq_neg_fortySeven (θ := AdjoinRoot.root f)
  · rw [(AdjoinRoot.powerBasis (Fact.out : Irreducible f).ne_zero).finrank]
    exact natDegree_X_pow_sub_C (-47 : ℚ)
  · have h := AdjoinRoot.mk_self (f := f)
    change AdjoinRoot.mk f (X ^ 2 - C (-47)) = 0 at h
    rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_neg, map_ofNat] at h
    exact sub_eq_zero.mp h

#print axioms NumberField.classNumber_eq_three_of_sq_eq_neg_twentyThree
#print axioms NumberField.classNumber_eq_five_of_sq_eq_neg_fortySeven
