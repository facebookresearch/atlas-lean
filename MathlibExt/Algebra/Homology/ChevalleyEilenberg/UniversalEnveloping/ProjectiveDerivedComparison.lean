/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveExtComparison
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.RightDerivedComparison

/-!
# Derived Hom comparisons for projective Lie modules

A projective underlying Lie module supplies the genuine enveloping CE
resolution. Its exterior cohomology therefore computes derived-category
Ext and the right-derived linear Hom functor for arbitrary coefficients.
The two endpoints retain the common carrier universe `max u v w`.

The comparisons reuse the existing first-variable Ext and native
right-derived linear Coyoneda natural isomorphisms. No Ext comparison,
result isomorphism, coefficient projectivity or flatness is an input.
The original free-case declarations and their source remain unchanged.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory Opposite
open scoped ModuleCat.Algebra

namespace ChevalleyEilenberg

variable (R : Type u) [CommRing R]
  (L : Type v) [LieRing L] [LieAlgebra R L]

local notation "U" => UniversalEnvelopingAlgebra R L

variable (M : ModuleCat.{w} U)

section Projective

variable [Module.Projective R L]

/-- Exterior cohomology with arbitrary left coefficients is derived
Ext from the lifted trivial enveloping module for a projective Lie module. -/
def leftCoefficientHomologyIsoDerivedExtOfProjective (n : ℕ) :
    (leftCoefficientCochainComplex R L M).homology n ≅
      ModuleCat.of R (Abelian.Ext (liftedEnvelopingTrivial.{u, v, w} R L)
        (liftedLeftCoefficient R L M) n) :=
  leftCoefficientHomologyIsoExtOfProjective R L M n ≪≫
    (Abelian.firstVariableLinearExtIso R (liftedEnvelopingTrivial.{u, v, w} R L) n).app
      (liftedLeftCoefficient R L M)

/-- Exterior cohomology computes right-derived linear Hom in the
coefficient variable, under projectivity of the underlying Lie module. -/
def leftCoefficientHomologyIsoRightDerivedOfProjective (n : ℕ) :
    (leftCoefficientCochainComplex R L M).homology n ≅
      ((((linearCoyoneda R (ModuleCat.{max u v w} U)).obj
        (op (liftedEnvelopingTrivial.{u, v, w} R L))).rightDerived n).obj
        (liftedLeftCoefficient R L M)) :=
  leftCoefficientHomologyIsoExtOfProjective R L M n ≪≫
    ((Abelian.rightDerivedLinearCoyonedaIsoFirstVariableExt R
      (liftedEnvelopingTrivial.{u, v, w} R L) n).app (liftedLeftCoefficient R L M)).symm

end Projective

section FreeSpecialization

variable [Module.Free R L]

/-- Under freeness, the new derived Ext comparison is the original
published map, rather than a different choice of comparison. -/
theorem leftCoefficientHomologyIsoDerivedExtOfProjective_eq_free (n : ℕ) :
    leftCoefficientHomologyIsoDerivedExtOfProjective R L M n =
      leftCoefficientHomologyIsoDerivedExt R L M n := by
  simp only [leftCoefficientHomologyIsoDerivedExtOfProjective,
    leftCoefficientHomologyIsoDerivedExt, leftCoefficientHomologyIsoExtOfProjective_eq_free]

/-- The right-derived Hom comparison also preserves the original
free-case map exactly. -/
theorem leftCoefficientHomologyIsoRightDerivedOfProjective_eq_free (n : ℕ) :
    leftCoefficientHomologyIsoRightDerivedOfProjective R L M n =
      leftCoefficientHomologyIsoRightDerived R L M n := by
  simp only [leftCoefficientHomologyIsoRightDerivedOfProjective,
    leftCoefficientHomologyIsoRightDerived, leftCoefficientHomologyIsoExtOfProjective_eq_free]

end FreeSpecialization

end ChevalleyEilenberg
