/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticOrderClassNumber

/-!
# Tests for the class number formula of quadratic orders
-/

set_option autoImplicit false

@[expose] public section

namespace QuadraticOrderClassNumberTest

open NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- For `f = 1` the formula is `h(𝒪_K) · [𝒪_Kˣ : 𝒪_Kˣ] = h(𝒪_K)`. -/
example (hK : Module.finrank ℚ K = 2) :
    (Nat.card (ClassGroup (orderOfConductor K 1)) : ℚ) *
        (isOrder_orderOfConductor (K := K) 1 one_pos).unitsInclMap.range.index =
      classNumber K := by
  have h := natCard_classGroup_orderOfConductor hK 1 one_pos
  simpa using h

/-- The imaginary quadratic case with conductor `6`. -/
example (hK : Module.finrank ℚ K = 2) [IsTotallyComplex K] :
    ∃ e : ℕ, (e = 1 ∨ e = 2 ∨ e = 3) ∧
      (Nat.card (ClassGroup (orderOfConductor K 6)) : ℚ) * e =
        classNumber K * 6 * ∏ p ∈ (6 : ℕ).primeFactors,
          (1 - (quadraticSplittingSign K p : ℚ) / p) := by
  obtain ⟨e, he, -, -, h⟩ := natCard_classGroup_orderOfConductor_of_isTotallyComplex hK 6
    (by norm_num)
  exact ⟨e, he, by exact_mod_cast h⟩

#check @natCard_classGroup_orderOfConductor
#check @natCard_classGroup_orderOfConductor_of_isTotallyComplex
#check @index_units_orderOfConductor
#check @index_range_residueUnitsMap_orderOfConductor
#check @orderOfConductor_ne_integralClosure

end QuadraticOrderClassNumberTest
