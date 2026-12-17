/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovInfinityFiltration
public import MathlibExt.CategoryTheory.Filtration.LinearFullStepColimit
import Mathlib.Tactic

/-!
# Exhaustion of the integer Postnikov image filtration

The original integer-indexed spectral image filtration has a full step at
$n+1$. This step is earned by the native interval support equations.
Its entire integer diagram therefore has ordinary right-derived cohomology
as its colimit, without restricting or replacing the diagram.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC wC uD vD wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- **Colimit of the complete integer filtration.** The original spectral
images at all $q\in\mathbb Z$ have colimit $H^n(R^+F(X))$. The full step at
$q=n+1$ follows from the original outside-interval vanishing.

Source: derived here. -/
def nativeRightDerivedPostnikovIntegerAbutmentIsColimit
    (X : DerivedCategory.Plus C) (n : ℤ) :
    IsColimit (Filtration.linearFullStepCocone
      (F.nativeRightDerivedPostnikovAbutmentFiltration X n).filtration) := by
  letI : IsIso ((F.nativeRightDerivedPostnikovAbutmentFiltration X n).
      filtration.ι.app (n + 1)) :=
    F.nativeRightDerivedPostnikovAbutmentFiltration_ι_isIso X n (n + 1) (by omega)
  exact Filtration.linearFullStepCoconeIsColimit
    (F.nativeRightDerivedPostnikovAbutmentFiltration X n).filtration (n + 1)

/-- **Original inclusion is the colimit structure map.** The map from each
integer image term into ordinary cohomology is its original filtration inclusion.

Source: derived here. -/
@[simp]
theorem nativeRightDerivedPostnikovIntegerAbutmentCocone_ι
    (X : DerivedCategory.Plus C) (n q : ℤ) :
    (Filtration.linearFullStepCocone
      (F.nativeRightDerivedPostnikovAbutmentFiltration X n).filtration).ι.app q =
      (F.nativeRightDerivedPostnikovAbutmentFiltration X n).filtration.ι.app q := rfl

end CategoryTheory.Functor
