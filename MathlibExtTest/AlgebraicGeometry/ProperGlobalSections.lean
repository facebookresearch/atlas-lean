/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProperGlobalSections
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! Tests for `MathlibExt.AlgebraicGeometry.ProperGlobalSections`. -/

open AlgebraicGeometry CategoryTheory

namespace ProperGlobalSectionsTest

#check @AlgebraicGeometry.isIso_appTop_of_isIntegral_of_isProper

/-- `Spec K` itself, with the identity as structure map and rational point. -/
example {K : Type} [Field K] :
    IsIso ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
      Scheme.Hom.appTop (𝟙 (Spec (CommRingCat.of K)))) :=
  isIso_appTop_of_isIntegral_of_isProper (𝟙 _) (𝟙 _) (Category.id_comp _)

/-- The structure map to the global functions is bijective. -/
example {K : Type} [Field K] {X : Scheme} [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of K))
    [IsProper f] (s : Spec (CommRingCat.of K) ⟶ X) (hs : s ≫ f = 𝟙 _) :
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop).hom := by
  have := isIso_appTop_of_isIntegral_of_isProper f s hs
  exact (ConcreteCategory.isIso_iff_bijective _).mp this

end ProperGlobalSectionsTest
