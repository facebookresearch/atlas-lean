/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SpectraSource.CategoryTheory.Monoidal.Mod.InternalHom

/-!
# Compatibility of the source-action internal Hom

The former import path provides the one-argument internal Hom and both evaluation laws.
The scalar crosses the source using the inverse braiding from the scalar to the source.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory BraidedCategory MonObj MonoidalClosed Limits
open scoped CategoryTheory.MonObj

namespace InternalHomSourceCompatibilityTests

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A : C} [MonObj A] [BraidedCategory C] [IsCommMonObj A]
  [MonoidalClosed C] [HasEqualizers C] (M N : Mod C A)

example : Mod C A ⥤ Mod C A := Mod.internalHom M

example : M.X ◁ ((Mod.internalHom M).obj N).mod.smul ≫
    MonoidalClosed.uncurry (Mod.ihomι M N) =
      (α_ M.X A _).inv ≫ ((β_ A M.X).inv ≫ γ[A, M.X]) ▷ _ ≫
        MonoidalClosed.uncurry (Mod.ihomι M N) :=
  Mod.whiskerLeft_internalHom_smul_comp_uncurry_ihomι M N

example {P : C} (f : N.X ⟶ P) :
    M.X ◁ ((Mod.internalHom M).obj N).mod.smul ≫
      MonoidalClosed.uncurry (Mod.ihomι M N) ≫ f =
        (α_ M.X A _).inv ≫ ((β_ A M.X).inv ≫ γ[A, M.X]) ▷ _ ≫
          MonoidalClosed.uncurry (Mod.ihomι M N) ≫ f :=
  Mod.whiskerLeft_internalHom_smul_comp_uncurry_ihomι_assoc M N f

end InternalHomSourceCompatibilityTests
