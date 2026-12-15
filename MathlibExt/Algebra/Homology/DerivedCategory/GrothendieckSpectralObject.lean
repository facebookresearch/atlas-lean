/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.GrothendieckOriginalHyperReader
public import Mathlib.CategoryTheory.Triangulated.TStructure.SpectralObject
public import Mathlib.Algebra.Homology.SpectralObject.FirstPage
import Mathlib.Tactic

/-!
# The native spectral object of the original mapped resolution

The standard t-structure on the bounded-below derived category gives the spectral object
of the localized original mapped resolution. Apply the native right-derived functor `RG⁺`
and the homology functor to obtain an abelian spectral object indexed by `EInt`.

The native cohomological core supplies its spectral sequence starting on page two.
Its first-page object is the hyperderived homology of the actual interval
`τ≥q τ<q+1 F(I)`. This construction retains the original coefficient morphisms through
the spectral-object functor; it has no convergence or page-identification premise.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject
open CategoryTheory.Abelian.SpectralObject.SpectralSequenceDataCore

namespace CategoryTheory.Functor

variable {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]
variable [HasDerivedCategory D] [HasDerivedCategory E] [EnoughInjectives D]
variable (G : D ⥤ E) [G.Additive]

/-- The spectral-object functor obtained from the native standard t-structure,
the native right-derived functor and the native homology functor. -/
def grothendieckSpectralObjectFunctor :
    DerivedCategory.Plus D ⥤ Abelian.SpectralObject E EInt :=
  (DerivedCategory.Plus.TStructure.t (C := D)).spectralObjectFunctor ⋙
    Functor.mapTriangulatedSpectralObject
      (G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι) EInt ⋙
    Triangulated.SpectralObject.mapHomologicalFunctorFunctor
      (DerivedCategory.homologyFunctor E 0) EInt

/-- The abelian spectral object of an original bounded-below derived object. -/
def grothendieckSpectralObject (A : DerivedCategory.Plus D) :
    Abelian.SpectralObject E EInt := (grothendieckSpectralObjectFunctor G).obj A

/-- The native cohomological spectral sequence of the original spectral object. -/
def grothendieckSpectralSequence (A : DerivedCategory.Plus D) :
    E₂CohomologicalSpectralSequence E :=
  (grothendieckSpectralObject G A).E₂SpectralSequence

/-- An original spectral-object interval is the native hyperderived homology of
the corresponding t-structure truncation interval. -/
def grothendieckSpectralObjectIntervalIso
    (A : DerivedCategory.Plus D) (n : ℤ) (a b : EInt) (hab : a ≤ b) :
    ((grothendieckSpectralObject G A).H n).obj (mk₁ (homOfLE hab)) ≅
      (DerivedCategory.Plus.homologyFunctor E n).obj
        (G.rightDerivedFunctorPlus.obj
          (((DerivedCategory.Plus.TStructure.t (C := D)).eTruncLT.obj b ⋙
            (DerivedCategory.Plus.TStructure.t (C := D)).eTruncGE.obj a).obj A)) :=
  Iso.refl _

/-- The actual page-two component identifies with the original hyperderived
cohomology of the interval retaining cohomological degree `q`. -/
def grothendieckSpectralSequenceE₂IntervalIso
    (A : DerivedCategory.Plus D) (p q : ℤ) :
    ((grothendieckSpectralSequence G A).page 2).X (p, q) ≅
      (DerivedCategory.Plus.homologyFunctor E (p + q)).obj
        (G.rightDerivedFunctorPlus.obj
          (((DerivedCategory.Plus.TStructure.t (C := D)).eTruncLT.obj ((q + 1 : ℤ) : EInt) ⋙
            (DerivedCategory.Plus.TStructure.t (C := D)).eTruncGE.obj (q : EInt)).obj A)) :=
  (grothendieckSpectralObject G A).spectralSequenceFirstPageXIso
    coreE₂Cohomological (p, q) (q : EInt) ((q + 1 : ℤ) : EInt) rfl rfl (p + q) rfl ≪≫
    grothendieckSpectralObjectIntervalIso G A (p + q) (q : EInt) ((q + 1 : ℤ) : EInt)
      (by simp)

end CategoryTheory.Functor

namespace CategoryTheory.InjectiveResolution

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E] [HasInjectiveResolutions C]
variable [HasDerivedCategory D] [HasDerivedCategory E] [EnoughInjectives D]
variable (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]

/-- The native spectral object of the localized original `F(Iₓ)`. -/
def originalGrothendieckSpectralObject {X : C} (I : InjectiveResolution X) :
    Abelian.SpectralObject E EInt :=
  G.grothendieckSpectralObject
    ((DerivedCategory.Plus.Q (C := D)).obj (mappedCochainPlus F I))

/-- The actual native spectral sequence on the original mapped-resolution model. -/
def originalGrothendieckSpectralSequence {X : C} (I : InjectiveResolution X) :
    E₂CohomologicalSpectralSequence E :=
  G.grothendieckSpectralSequence
    ((DerivedCategory.Plus.Q (C := D)).obj (mappedCochainPlus F I))

/-- Every original coefficient transformation induces its actual spectral-object
map through the native localization and spectral-object functors. -/
def originalGrothendieckSpectralObjectCoefficientMap
    {F' : C ⥤ D} [F'.Additive] (α : F ⟶ F') {X : C} (I : InjectiveResolution X) :
    originalGrothendieckSpectralObject F G I ⟶
      originalGrothendieckSpectralObject F' G I :=
  (G.grothendieckSpectralObjectFunctor).map
    ((DerivedCategory.Plus.Q (C := D)).map (ObjectProperty.homMk
      (HomologicalComplex.extendMap
        ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex)
        ComplexShape.embeddingUpNat)))

end CategoryTheory.InjectiveResolution
