/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveRetract

/-!
# Enveloping resolutions for projective Lie modules

Let R be a commutative ring and L an R-Lie algebra whose underlying R-module
is projective. The regular enveloping CE terms are projective over U_R(L),
and their actual augmentation is a quasi-isomorphism by the free-cover
arrow-retract comparison. They therefore give a projective resolution of
the lifted trivial enveloping module.

The resolution is chain-homotopy equivalent to every other projective
resolution of that module. For an additive functor to an independently
sized abelian category, the homology of its mapped CE complex computes its
left-derived values.
-/

@[expose] public section
noncomputable section
open CategoryTheory

universe u v a c

namespace ChevalleyEilenberg

variable (R : Type u) [CommRing R]
  (L : Type v) [LieRing L] [LieAlgebra R L] [Module.Projective R L]

local notation "U" => UniversalEnvelopingAlgebra R L

/-- For an R-Lie algebra L over a commutative ring, assume only Module.Projective R L.
The enveloping CE complex and its canonical augmentation form a projective resolution
of the lifted trivial U_R(L)-module. -/
def envelopingProjectiveResolutionOfProjective :
    ProjectiveResolution (envelopingTrivialObject R L) where
  complex := envelopingComplex R L
  projective := fun n => inferInstance
  π := envelopingAugmentation R L
  quasiIso := envelopingAugmentation_quasiIso_of_projective R L

/-- For a projective R-Lie module L, the underlying complex of the canonical projective
resolution of the lifted trivial U_R(L)-module is the actual enveloping CE complex. -/
@[simp]
theorem envelopingProjectiveResolutionOfProjective_complex :
    (envelopingProjectiveResolutionOfProjective R L).complex = envelopingComplex R L := rfl

/-- For a projective R-Lie module L, the resolution augmentation is the actual enveloping
CE augmentation to the complex concentrated in degree zero at the lifted trivial module. -/
@[simp]
theorem envelopingProjectiveResolutionOfProjective_π :
    (envelopingProjectiveResolutionOfProjective R L).π = envelopingAugmentation R L := rfl

/-- For a projective R-Lie module L and any projective resolution Q of its lifted trivial
enveloping module, the actual CE complex is chain-homotopy equivalent to Q.complex. -/
def envelopingResolutionHomotopyEquivOfProjective
    (Q : ProjectiveResolution (envelopingTrivialObject R L)) :
    HomotopyEquiv (envelopingComplex R L) Q.complex :=
  ProjectiveResolution.homotopyEquiv (envelopingProjectiveResolutionOfProjective R L) Q

variable {D : Type a} [Category.{c} D] [Abelian D]

/-- Let R be a commutative ring and L a projective R-Lie module. For an additive functor
F from U_R(L)-modules in the common carrier world to an abelian category D, the degree-n
homology of F applied to the actual CE complex is isomorphic to F.leftDerived n at the
lifted trivial module. The object and morphism worlds of D are independent of R and L. -/
def envelopingHomologyIsoLeftDerivedOfProjective
    (F : ModuleCat.{max u v} U ⥤ D) [F.Additive] (n : ℕ) :
    (((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (envelopingComplex R L)).homology n) ≅
        (F.leftDerived n).obj (envelopingTrivialObject R L) :=
  ((envelopingProjectiveResolutionOfProjective R L).isoLeftDerivedObj F n).symm

end ChevalleyEilenberg
