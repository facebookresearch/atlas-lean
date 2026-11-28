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

/-- The class group of the ring of integers, viewed as an order, is finite. -/
example : Finite (ClassGroup (integralClosure ℤ K)) :=
  (IsOrder.finite_classGroup_and_index_ne_zero IsOrder.isOrder_integralClosure).1

/-- The class `[α𝒪_K ∩ O]` of a unit is trivial. -/
example [IsFractionRing O K] (hO : IsOrder K O) (u : (integralClosure ℤ K)ˣ) :
    hO.coprimeClass u = 1 :=
  hO.coprimeClass_unit u

#check @IsOrder.residueClassHom
#check @IsOrder.range_residueClassHom
#check @IsOrder.ker_residueClassHom
#check @IsOrder.comap_range_residueUnitsMap
#check @IsOrder.residueUnitsMap_injective
#check @IsOrder.index_range_residueUnitsMap_mul_natCard
#check @IsOrder.spanSingleton_mul_coe_comap_eq
#check @IsOrder.comap_conductorIdeal_ne_bot

end OrderClassNumberFormulaTest
