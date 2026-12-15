/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.KernelBoundaryExactFunctorTransport
public import MathlibExt.Algebra.Homology.ZeroDifferentialCoefficientTransport
public import MathlibExtTest.Algebra.Homology.KernelBoundaryUnitLoopZModFourTests

/-!
# Forgetful transport of the actual nonzero Unit-loop boundary

The native functor from `ZMod 4` modules to abelian groups is exact. Its
canonical boundary comparison sends the original class read as two to a
nonzero boundary of the mapped complex. The actual coefficient-two map
still kills this transported class. Zero-differential comparisons use
the separate zero-morphism-preserving coefficient API.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open KernelBoundaryUnitLoopZModFourTests

namespace KernelBoundaryForgetfulTransportTests

local notation "F" => forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

local instance : PreservesFiniteLimits F :=
  Functor.preservesFiniteLimits_of_preservesHomology F

local instance : PreservesFiniteColimits F :=
  Functor.preservesFiniteColimits_of_preservesHomology F

/-- **Original mapped loop complex.** Let $F$ be the actual forgetful functor from $\mathbb
Z/4\mathbb Z$-modules to abelian groups, and let $K$ be the one-degree loop complex with
differential $2$. The complex $FK$ retains the actual term and differential of $K$ as maps of
abelian groups.

Source: derived here. -/
def imageK := (F.mapHomologicalComplex (ComplexShape.refl Unit)).obj K

/-- **Original mapped coefficient-two endomorphism.** Let $F$ be the actual forgetful functor from
$\mathbb Z/4\mathbb Z$-modules to abelian groups, and let $K$ be the one-degree loop complex
with differential $2$. The map $FK\to FK$ is the coefficient image of the given
multiplication-by-$2$ complex map.

Source: derived here. -/
def imageCoefficient := (F.mapHomologicalComplex (ComplexShape.refl Unit)).map coefficientTwo

/-- **Canonical boundary of the mapped complex.** Let $F$ be the actual forgetful functor from
$\mathbb Z/4\mathbb Z$-modules to abelian groups, and let $K$ be the one-degree loop complex
with differential $2$. The object $B(FK)$ is the kernel of its actual cycle-to-homology
projection.

Source: derived here. -/
abbrev imageB := imageK.boundaries ()

/-- **Canonical inclusion of the mapped boundary.** Let $F$ be the actual forgetful functor from
$\mathbb Z/4\mathbb Z$-modules to abelian groups, and let $K$ be the one-degree loop complex
with differential $2$. The reader $B(FK)\to F(R)$ is the boundary inclusion of the original
mapped complex.

Source: derived here. -/
def imageReader : imageB ⟶ F.obj M :=
  HomologicalComplex.KernelBoundary.inclusion imageK ()

/-- **Actual transported nonzero boundary class.** Let $F$ be the actual forgetful functor from
$\mathbb Z/4\mathbb Z$-modules to abelian groups, and let $K$ be the one-degree loop complex
with differential $2$. The exact-coefficient boundary comparison sends the original boundary
class read as $2$ to a class in $B(FK)$ with the same value under its native inclusion.

Source: derived here. -/
def imageClass : imageB :=
  (HomologicalComplex.KernelBoundary.exactBoundaryIso F K ()).hom.hom boundaryClass

theorem imageClass_read : imageReader.hom imageClass = (2 : R) := by
  have h := congrArg (fun f : F.obj B ⟶ F.obj M => f.hom boundaryClass)
    (HomologicalComplex.KernelBoundary.exactBoundaryIso_hom_inclusion F K ())
  change imageReader.hom imageClass = reader.hom boundaryClass at h
  exact h.trans boundaryClass_read

theorem imageClass_ne_zero : imageClass ≠ 0 := by
  intro h
  have e := imageClass_read
  rw [h, map_zero] at e
  exact (show (2 : R) ≠ 0 from by decide) e.symm

theorem imageCoefficient_boundary_zero :
    (HomologicalComplex.KernelBoundary.map imageCoefficient ()).hom imageClass = 0 := by
  have h := congrArg (fun f : F.obj B ⟶ imageB => f.hom boundaryClass)
    (HomologicalComplex.KernelBoundary.exactBoundaryIso_naturality F coefficientTwo ())
  change (HomologicalComplex.KernelBoundary.exactBoundaryIso F K ()).hom.hom
      ((HomologicalComplex.KernelBoundary.map coefficientTwo ()).hom boundaryClass) =
    (HomologicalComplex.KernelBoundary.map imageCoefficient ()).hom imageClass at h
  rw [boundaryMap_coefficientTwo_zero, map_zero] at h
  exact h.symm

example : imageReader.hom imageClass = (2 : R) := imageClass_read
example : imageClass ≠ 0 := imageClass_ne_zero
example : (HomologicalComplex.KernelBoundary.map imageCoefficient ()).hom imageClass = 0 :=
  imageCoefficient_boundary_zero
example : (HomologicalComplex.KernelBoundary.outgoingRow imageK () ()).ShortExact :=
  HomologicalComplex.KernelBoundary.outgoingRow_shortExact_map F K () ()
    (HomologicalComplex.KernelBoundary.outgoingRow_shortExact_of_rel K () () rfl)
example : ((HomologicalComplex.ZeroDifferential.coefficientFunctor F).obj Zobject).obj =
    (F.mapHomologicalComplex (ComplexShape.refl Unit)).obj Z := rfl
example : HomologicalComplex.zeroDifferentialClassMap
    ((HomologicalComplex.ZeroDifferential.coefficientFunctor F).obj Zobject).obj ()
    ((HomologicalComplex.ZeroDifferential.coefficientFunctor F).obj Zobject).property ≫
      (HomologicalComplex.ZeroDifferential.homologyDegreeIso AddCommGrpCat.{0}
        (ComplexShape.refl Unit) ()).hom.app
          ((HomologicalComplex.ZeroDifferential.coefficientFunctor F).obj Zobject) =
    𝟙 (F.obj M) := HomologicalComplex.ZeroDifferential.homologyIso_class _ _ _ _

end KernelBoundaryForgetfulTransportTests
