/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# The original single short-exact triangle in the bounded-below derived category

The native distinguished single triangle of a short exact sequence lifts through the
fully faithful bounded-below inclusion. Its first two maps are the original single
images, and its connecting map is the native connecting map transported by the single
and shift comparisons.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
variable {S : ShortComplex C} (hS : S.ShortExact)

/-- The original native single connecting map transported to the bounded-below category. -/
def nativeSingleConnectingPlus :
    (DerivedCategory.Plus.singleFunctor C 0).obj S.X₃ ⟶
      ((DerivedCategory.Plus.singleFunctor C 0).obj S.X₁)⟦(1 : ℤ)⟧ :=
  DerivedCategory.Plus.ι.preimage
    ((DerivedCategory.Plus.singleFunctorιIso C 0).hom.app S.X₃ ≫ hS.singleδ ≫
      ((DerivedCategory.Plus.singleFunctorιIso C 0).inv.app S.X₁)⟦(1 : ℤ)⟧' ≫
      (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app
        ((DerivedCategory.Plus.singleFunctor C 0).obj S.X₁))

/-- The original single triangle, now in the native bounded-below derived category. -/
def nativeSingleTrianglePlus : Triangle (DerivedCategory.Plus C) :=
  Triangle.mk ((DerivedCategory.Plus.singleFunctor C 0).map S.f)
    ((DerivedCategory.Plus.singleFunctor C 0).map S.g) hS.nativeSingleConnectingPlus

/-- The lifted triangle has the actual native single triangle as its image. -/
def nativeSingleTrianglePlusIso :
    DerivedCategory.Plus.ι.mapTriangle.obj hS.nativeSingleTrianglePlus ≅ hS.singleTriangle :=
  Triangle.isoMk _ _ ((DerivedCategory.Plus.singleFunctorιIso C 0).app S.X₁)
    ((DerivedCategory.Plus.singleFunctorιIso C 0).app S.X₂)
    ((DerivedCategory.Plus.singleFunctorιIso C 0).app S.X₃)
    ((DerivedCategory.Plus.singleFunctorιIso C 0).hom.naturality S.f)
    ((DerivedCategory.Plus.singleFunctorιIso C 0).hom.naturality S.g)
    (by simp [nativeSingleTrianglePlus, nativeSingleConnectingPlus,
      Category.assoc, ← Functor.map_comp])

/-- The original lifted short-exact single triangle is distinguished. -/
theorem nativeSingleTrianglePlus_distinguished :
    hS.nativeSingleTrianglePlus ∈ distTriang (DerivedCategory.Plus C) := by
  apply (DerivedCategory.Plus.ι.map_distinguished_iff _).1
  exact isomorphic_distinguished _ hS.singleTriangle_distinguished _
    hS.nativeSingleTrianglePlusIso

end CategoryTheory.ShortComplex.ShortExact
