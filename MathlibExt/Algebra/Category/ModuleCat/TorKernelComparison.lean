/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.KernelComparisonObstruction
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-!
# Tor and scalar-extension kernel comparisons

Mathlib's native Tor derives the tensor functor in its second variable.
For an epic morphism with projective source, its first Tor object is the
kernel of the original tensor-kernel comparison. Without projectivity,
the cokernel of the preceding Tor map is that kernel.

The same derived boundary also computes scalar-extension comparisons for
arbitrary maps of commutative rings. Their exactness comes from the native
extension/restriction adjunction, without flatness of the coefficients.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace CategoryTheory.LeftDerivedDelta

universe uC vC

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasProjectiveResolutions C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalClosed C] (A : C) {X Y : C} (f : X ⟶ Y) [Epi f]

/-- The native Tor boundary maps onto the original tensor-comparison obstruction. -/
def torKernelComparisonBoundary :
    ((Tor C 1).obj A).obj Y ⟶ kernel (kernelComparison f ((tensoringLeft C).obj A)) :=
  kernelComparisonBoundary ((tensoringLeft C).obj A) f

theorem torKernelComparisonBoundary_epi : Epi (torKernelComparisonBoundary A f) :=
  kernelComparisonBoundary_epi ((tensoringLeft C).obj A) f

/-- The first Tor map supplies all relations in the comparison obstruction. -/
def torKernelComparisonCokernelIso :
    cokernel (((Tor C 1).obj A).map f) ≅
      kernel (kernelComparison f ((tensoringLeft C).obj A)) :=
  kernelComparisonDerivedCokernelIso ((tensoringLeft C).obj A) f

@[reassoc (attr := simp)]
theorem cokernel_π_torKernelComparisonCokernelIso_hom :
    cokernel.π (((Tor C 1).obj A).map f) ≫ (torKernelComparisonCokernelIso A f).hom =
      torKernelComparisonBoundary A f :=
  cokernel_π_kernelComparisonDerivedCokernelIso_hom ((tensoringLeft C).obj A) f

/-- A projective presentation identifies the native first Tor object itself. -/
def torFirstKernelComparisonIso [Projective X] :
    ((Tor C 1).obj A).obj Y ≅ kernel (kernelComparison f ((tensoringLeft C).obj A)) :=
  kernelComparisonFirstDerivedIso ((tensoringLeft C).obj A) f

@[reassoc (attr := simp)]
theorem torFirstKernelComparisonIso_hom_ι [Projective X] :
    (torFirstKernelComparisonIso A f).hom ≫
        kernel.ι (kernelComparison f ((tensoringLeft C).obj A)) =
      kernelComparisonDelta ((tensoringLeft C).obj A) f :=
  kernelComparisonFirstDerivedIso_hom_ι ((tensoringLeft C).obj A) f

end CategoryTheory.LeftDerivedDelta

namespace ModuleCat

universe uR uS uM

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]
  (σ : R →+* S) {M N : ModuleCat.{max uR uS uM} R} (f : M ⟶ N) [Epi f]

attribute [local instance] CochainComplex.HomComplex.Cochain.extendScalars_additive

/-- Scalar extension has its actual first-derived boundary onto the comparison kernel. -/
def extendScalarsKernelComparisonBoundary :
    ((extendScalars.{uR, uS, max uR uS uM} σ).leftDerived 1).obj N ⟶
      kernel (kernelComparison f (extendScalars σ)) :=
  LeftDerivedDelta.kernelComparisonBoundary (extendScalars σ) f

theorem extendScalarsKernelComparisonBoundary_epi :
    Epi (extendScalarsKernelComparisonBoundary σ f) :=
  LeftDerivedDelta.kernelComparisonBoundary_epi (extendScalars σ) f

/-- Projectivity of the source, not coefficient flatness, identifies the first derived object. -/
def extendScalarsFirstDerivedKernelIso [Projective M] :
    ((extendScalars.{uR, uS, max uR uS uM} σ).leftDerived 1).obj N ≅
      kernel (kernelComparison f (extendScalars σ)) :=
  LeftDerivedDelta.kernelComparisonFirstDerivedIso (extendScalars σ) f

@[reassoc (attr := simp)]
theorem extendScalarsFirstDerivedKernelIso_hom_ι [Projective M] :
    (extendScalarsFirstDerivedKernelIso σ f).hom ≫
        kernel.ι (kernelComparison f (extendScalars σ)) =
      LeftDerivedDelta.kernelComparisonDelta (extendScalars σ) f :=
  LeftDerivedDelta.kernelComparisonFirstDerivedIso_hom_ι (extendScalars σ) f

end ModuleCat
