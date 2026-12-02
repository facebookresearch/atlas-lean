/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.DoubleCosetOperator

open Matrix Pointwise ModularForm

#check @CuspForm.doubleCosetMap
#check @CuspForm.coe_doubleCosetMap_eq_sum
#check @CuspForm.doubleCosetMap_eq_of_eq
#check @CuspForm.doubleCosetOperator

-- For `α = 1` the double coset is `Γ = Γ * {1}`, and the operator is the identity.
example (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] (k : ℤ) (f : CuspForm Γ k) :
    CuspForm.doubleCosetMap Γ 1 f = f := by
  have h1 : (Γ : Set (GL (Fin 2) ℝ)) * {GeneralLinearGroup.map (Rat.castHom ℝ) 1} *
      (Γ : Set (GL (Fin 2) ℝ)) = ⋃ a ∈ ({1} : Finset (GL (Fin 2) ℝ)),
        (Γ : Set (GL (Fin 2) ℝ)) * {a} := by
    simp [coe_mul_coe]
  ext τ
  rw [CuspForm.coe_doubleCosetMap_eq_sum Γ 1 f h1 (by simp)]
  simp
