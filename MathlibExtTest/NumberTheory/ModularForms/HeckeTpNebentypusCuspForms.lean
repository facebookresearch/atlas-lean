/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeTpNebentypusCuspForms

open CongruenceSubgroup Matrix

-- `T_p` on cusp forms with character: the character and the `q`-coefficients of `T_p g`.
#check @CuspForm.hasNebentypus_heckeT_and_qCoeff

-- On cusp forms, `CuspForm.heckeT` is `ModularForm.heckeTGamma1`.
#check @CuspForm.toModularFormₗ_heckeT

-- Level `1`, trivial character, `p = 2`: `T_2 g` has trivial character and
-- `a₂(T_2 g) = a₄(g) + 2^(k-1) a₁(g)`.
example (k : ℤ) (g : CuspForm ((Gamma1 1).map (SpecialLinearGroup.mapGL ℝ)) k)
    (hg : g.HasNebentypus (1 : DirichletCharacter ℂ 1)) :
    (CuspForm.heckeT 1 le_rfl 2 Nat.prime_two.ne_zero g).HasNebentypus
        (1 : DirichletCharacter ℂ 1) ∧
      ModularFormClass.qCoeff ⇑(CuspForm.heckeT 1 le_rfl 2 Nat.prime_two.ne_zero g) 2 =
        ModularFormClass.qCoeff ⇑g 4 + (2 : ℂ) ^ (k - 1) * ModularFormClass.qCoeff ⇑g 1 := by
  obtain ⟨h1, h2⟩ := CuspForm.hasNebentypus_heckeT_and_qCoeff hg Nat.prime_two (by norm_num)
  have hε : (1 : DirichletCharacter ℂ 1) ((2 : ℕ) : ZMod 1) = 1 := by
    rw [Subsingleton.elim ((2 : ℕ) : ZMod 1) 1, map_one]
  refine ⟨h1, ?_⟩
  rw [h2 2, hε]
  norm_num

-- Level `4`, a character `ε` modulo `4`, `p = 5`: `a₅(T_5 g) = a₂₅(g) + ε(5) 5^(k-1) a₁(g)`.
example (k : ℤ) (ε : DirichletCharacter ℂ 4)
    (g : CuspForm ((Gamma1 4).map (SpecialLinearGroup.mapGL ℝ)) k) (hg : g.HasNebentypus ε) :
    ModularFormClass.qCoeff ⇑(CuspForm.heckeT 4 le_rfl 5 Nat.prime_five.ne_zero g) 5 =
      ModularFormClass.qCoeff ⇑g 25 +
        ε ((5 : ℕ) : ZMod 4) * ((5 : ℕ) : ℂ) ^ (k - 1) * ModularFormClass.qCoeff ⇑g 1 := by
  rw [(CuspForm.hasNebentypus_heckeT_and_qCoeff hg Nat.prime_five (by norm_num)).2 5]
  norm_num

-- Level `4`, `p = 5`, `n = 2` with `5 ∤ 2`: the second term vanishes, `a₂(T_5 g) = a₁₀(g)`.
example (k : ℤ) (ε : DirichletCharacter ℂ 4)
    (g : CuspForm ((Gamma1 4).map (SpecialLinearGroup.mapGL ℝ)) k) (hg : g.HasNebentypus ε) :
    ModularFormClass.qCoeff ⇑(CuspForm.heckeT 4 le_rfl 5 Nat.prime_five.ne_zero g) 2 =
      ModularFormClass.qCoeff ⇑g 10 := by
  rw [CuspForm.qCoeff_heckeT_of_hasNebentypus Nat.prime_five (by norm_num) hg 2]
  norm_num

-- The character part on its own, by dot notation on the hypothesis.
example (k : ℤ) (ε : DirichletCharacter ℂ 4)
    (g : CuspForm ((Gamma1 4).map (SpecialLinearGroup.mapGL ℝ)) k) (hg : g.HasNebentypus ε) :
    (CuspForm.heckeT 4 le_rfl 5 Nat.prime_five.ne_zero g).HasNebentypus ε :=
  hg.heckeT Nat.prime_five (by norm_num)

-- Level `4`, `p = 3`: as a modular form, `T_3 g` is `ModularForm.heckeTGamma1` of `g`.
example (k : ℤ) (g : CuspForm ((Gamma1 4).map (SpecialLinearGroup.mapGL ℝ)) k) :
    CuspForm.toModularFormₗ (CuspForm.heckeT 4 le_rfl 3 Nat.prime_three.ne_zero g) =
      ModularForm.heckeTGamma1 Nat.prime_three (CuspForm.toModularFormₗ g) :=
  CuspForm.toModularFormₗ_heckeT Nat.prime_three (by norm_num) g
