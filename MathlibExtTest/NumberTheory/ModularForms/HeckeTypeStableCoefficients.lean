/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeTypeStableCoefficients

/-! Tests for `MathlibExt.NumberTheory.ModularForms.HeckeTypeStableCoefficients`. -/

open CongruenceSubgroup ModularForm Matrix
open scoped ModularForm

namespace HeckeTypeStableCoefficientsTest

#check @ModularForm.exists_heckeT_of_hasNebentypus
#check @ModularForm.qCoeff_heckeTGamma1

variable {k : ℤ} {ε : DirichletCharacter ℂ 4}
  {f : ModularForm ((Gamma1 4).map (SpecialLinearGroup.mapGL ℝ)) k}

-- At level `4` and `p = 3`, on a form of type `(k, ε)`, `T_3 f = U_3 f + ε(3) f ∣[k] (3 0; 0 1)`,
-- evaluated at a point.
example (hf : HasNebentypus ε f) (τ : UpperHalfPlane) :
    ModularForm.heckeTGamma1 (N := 4) Nat.prime_three f τ =
      heckeU k 3 ⇑f τ + ε ((3 : ℕ) : ZMod 4) * (⇑f ∣[k] heckeDiagMatrix 3) τ := by
  rw [coe_heckeTGamma1_of_hasNebentypus Nat.prime_three (by norm_num) hf]
  rfl

-- The coefficient of `q²` of `T_3 f`: as `3 ∤ 2`, it is `a₆(f)` alone.
example (hf : HasNebentypus ε f) :
    ModularFormClass.qCoeff ⇑(ModularForm.heckeTGamma1 (N := 4) Nat.prime_three f) 2 =
      ModularFormClass.qCoeff ⇑f 6 := by
  rw [qCoeff_heckeTGamma1 Nat.prime_three (by norm_num) hf 2]
  norm_num

-- The coefficient of `q³` of `T_3 f`: `a₉(f) + ε(3) 3^(k-1) a₁(f)`.
example (hf : HasNebentypus ε f) :
    ModularFormClass.qCoeff ⇑(ModularForm.heckeTGamma1 (N := 4) Nat.prime_three f) 3 =
      ModularFormClass.qCoeff ⇑f 9 +
        ε ((3 : ℕ) : ZMod 4) * ((3 : ℕ) : ℂ) ^ (k - 1) * ModularFormClass.qCoeff ⇑f 1 := by
  rw [qCoeff_heckeTGamma1 Nat.prime_three (by norm_num) hf 3]
  norm_num

-- The constant term, the edge case `n = 0`: `a₀(T_3 f) = (1 + ε(3) 3^(k-1)) a₀(f)`.
example (hf : HasNebentypus ε f) :
    ModularFormClass.qCoeff ⇑(ModularForm.heckeTGamma1 (N := 4) Nat.prime_three f) 0 =
      (1 + ε ((3 : ℕ) : ZMod 4) * ((3 : ℕ) : ℂ) ^ (k - 1)) * ModularFormClass.qCoeff ⇑f 0 := by
  rw [qCoeff_heckeTGamma1 Nat.prime_three (by norm_num) hf 0]
  simp only [mul_zero, dvd_zero, ↓reduceIte, Nat.zero_div]
  ring

end HeckeTypeStableCoefficientsTest
