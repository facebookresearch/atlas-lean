/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ReducedPolynomialDiscriminantForms

open MetaMathlibExt Polynomial

-- The complete index is an actual bijection, so it gives the cardinality.
example : Nat.card (ReducedPolynomialForm (K := ZMod 3) (1 - X ^ 5)) = 10 := by
  obtain ⟨e,_⟩ := quintic_discriminant_f3_ten_reduced_forms
  rw [← Nat.card_congr e]; simp

-- At cubic discriminant there is one point at infinity as well as five affine pairs.
example : letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    Nat.card (ReducedPolynomialForm (K := ZMod 5) (1 - X ^ 3)) = 6 :=
  cubic_five_six_reduced_forms.1
