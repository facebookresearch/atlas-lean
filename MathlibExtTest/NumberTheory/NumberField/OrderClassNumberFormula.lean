/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.OrderClassNumberFormula

/-!
# Tests for the class number formula of an order
-/

set_option autoImplicit false

@[expose] public section

namespace OrderClassNumberFormulaTest

open NumberField

variable {K : Type*} [Field K] [NumberField K] {O : Subalgebra ℤ K}

/-- Conrad's Theorem 5.3 for a general order. -/
example [IsFractionRing O K] (hO : IsOrder K O) :
    Nat.card (ClassGroup O) * hO.unitsInclMap.range.index =
      Nat.card (ClassGroup (integralClosure ℤ K)) * hO.residueUnitsMap.range.index :=
  hO.natCard_classGroup_mul_index

/-- The class group of an order is finite and its unit index is finite. -/
example [IsFractionRing O K] (hO : IsOrder K O) :
    Finite (ClassGroup O) ∧ hO.unitsInclMap.range.index ≠ 0 :=
  hO.finite_classGroup_and_index_ne_zero

/-- The class `[1𝒪_K ∩ O]` is trivial. -/
example [IsFractionRing O K] (hO : IsOrder K O) : hO.coprimeClass 1 = 1 :=
  hO.coprimeClass_one

/-- The convention for `α = 0`: `coprimeClass 0` is the trivial class. -/
example [IsFractionRing O K] (hO : IsOrder K O) : hO.coprimeClass 0 = 1 := by
  simp [IsOrder.coprimeClass]

#check @IsOrder.residueClassHom
#check @IsOrder.range_residueClassHom
#check @IsOrder.ker_residueClassHom
#check @IsOrder.comap_range_residueUnitsMap
#check @IsOrder.residueUnitsMap_injective
#check @IsOrder.index_range_residueUnitsMap_mul_natCard
#check @IsOrder.spanSingleton_mul_coe_comap_eq

end OrderClassNumberFormulaTest
