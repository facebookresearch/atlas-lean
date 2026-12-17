/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.HomologicalCompositionNaturality
public import MathlibExt.Algebra.Homology.SpectralObject.NativeSpectralSequenceMap
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikov

/-!
# Coefficient maps of the original right-derived Postnikov sequence

For an additive coefficient transformation \(\tau:G\to G'\), native right
derivation gives a shift-compatible transformation \(R^+G\to R^+G'\).
Applying it to the original Postnikov interval functors constructs a map
of their spectral objects and of the same integer spectral sequences.
The degreewise interval component is \(H^n(R^+\tau)\), so the ordinary full
interval, object maps and native connecting morphisms are retained.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open CategoryTheory.Triangulated.TStructure

namespace CategoryTheory.Functor

universe uC vC wC uA vA wA

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
  {G G' G'' : C ⥤ A} [G.Additive] [G'.Additive] [G''.Additive]

/-- **Coefficient map of the original Postnikov spectral object.** The
transformation \(R^+\tau\) acts on the same interval objects of \(X\).
The map is constructed from the native shift and connecting-map squares.

Source: derived here. -/
def nativeRightDerivedPostnikovCoefficientMap (τ : G ⟶ G') (X : DerivedCategory.Plus C) :
    nativeRightDerivedPostnikovSpectralObject G X ⟶
      nativeRightDerivedPostnikovSpectralObject G' X :=
  Triangulated.SpectralObject.mapHomologicalFunctorCoefficientNatTrans
    (DerivedCategory.Plus.homologyFunctor A 0)
    ((DerivedCategory.Plus.TStructure.t (C := C)).spectralObject X)
    τ.rightDerivedFunctorPlus

/-- **The original interval component.** At degree \(n\) and interval
\(S\), the coefficient map is \(H^n(R^+\tau)\) on the original truncation.

Source: derived here. -/
@[simp]
theorem nativeRightDerivedPostnikovCoefficientMap_hom_app
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) (n : ℤ) (S : ComposableArrows EInt 1) :
    ((nativeRightDerivedPostnikovCoefficientMap τ X).hom n).app S =
      (DerivedCategory.Plus.homologyFunctor A n).map
        (τ.rightDerivedFunctorPlus.app
          (nativePostnikovInterval (DerivedCategory.Plus.TStructure.t (C := C))
            X (S.obj 0) (S.obj 1))) := by
  exact Triangulated.SpectralObject.mapHomologicalFunctorCoefficientNatTrans_hom_app
    (DerivedCategory.Plus.homologyFunctor A 0) _ τ.rightDerivedFunctorPlus n S

/-- **The same integer spectral-sequence map.** The native page and
successor construction applies to the actual coefficient spectral-object
map; no spectral-sequence map is assumed.

Source: derived here. -/
def nativeRightDerivedPostnikovCoefficientSpectralSequenceMap
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) :
    nativeRightDerivedPostnikovSpectralSequence G X ⟶
      nativeRightDerivedPostnikovSpectralSequence G' X :=
  (nativeRightDerivedPostnikovCoefficientMap τ X).nativeSpectralSequenceMap
    Abelian.SpectralObject.coreE₂Cohomological

/-- **Original fixed-page component.** The constructed sequence map
uses the native page map of the original coefficient spectral-object map.

Source: derived here. -/
@[simp]
theorem nativeRightDerivedPostnikovCoefficientSpectralSequenceMap_hom
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) (r : ℤ) (hr : 2 ≤ r) :
    (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X).hom r hr =
      (nativeRightDerivedPostnikovCoefficientMap τ X).spectralSequencePageMap
        Abelian.SpectralObject.coreE₂Cohomological r hr := rfl

/-- **Full-interval coefficient square.** The map on the complete
Postnikov interval is the map on ordinary cohomology of \(R^+\tau_X\).

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovCoefficientMap_fullInterval
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) (n : ℤ) :
    ((nativeRightDerivedPostnikovCoefficientMap τ X).hom n).app
        (ComposableArrows.mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) ≫
        (nativeRightDerivedPostnikovFullIntervalIso G' X n).hom =
      (nativeRightDerivedPostnikovFullIntervalIso G X n).hom ≫
        (DerivedCategory.Plus.homologyFunctor A n).map
          (τ.rightDerivedFunctorPlus.app X) := by
  rw [nativeRightDerivedPostnikovCoefficientMap_hom_app]
  change (DerivedCategory.Plus.homologyFunctor A n).map
      (τ.rightDerivedFunctorPlus.app X) ≫ 𝟙 _ =
    𝟙 _ ≫ (DerivedCategory.Plus.homologyFunctor A n).map
      (τ.rightDerivedFunctorPlus.app X)
  simp only [Category.id_comp, Category.comp_id]

/-- **Original derived-object and coefficient square.** A morphism
\(f:X\to Y\) commutes with \(\tau\) on all native Postnikov intervals.

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovCoefficientMap_naturality
    (τ : G ⟶ G') {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) :
    nativeRightDerivedPostnikovSpectralObjectMap G f ≫
        nativeRightDerivedPostnikovCoefficientMap τ Y =
      nativeRightDerivedPostnikovCoefficientMap τ X ≫
        nativeRightDerivedPostnikovSpectralObjectMap G' f := by
  apply Abelian.SpectralObject.Hom.ext
  funext n
  apply NatTrans.ext'
  funext S
  rw [NatTrans.comp_app, NatTrans.comp_app,
    nativeRightDerivedPostnikovCoefficientMap_hom_app,
    nativeRightDerivedPostnikovCoefficientMap_hom_app]
  change (DerivedCategory.Plus.homologyFunctor A n).map
      (G.rightDerivedFunctorPlus.map
        (((DerivedCategory.Plus.TStructure.t (C := C)).ω₁.obj S).map f)) ≫
      (DerivedCategory.Plus.homologyFunctor A n).map
        (τ.rightDerivedFunctorPlus.app
          (nativePostnikovInterval (DerivedCategory.Plus.TStructure.t (C := C))
            Y (S.obj 0) (S.obj 1))) =
    (DerivedCategory.Plus.homologyFunctor A n).map
        (τ.rightDerivedFunctorPlus.app
          (nativePostnikovInterval (DerivedCategory.Plus.TStructure.t (C := C))
            X (S.obj 0) (S.obj 1))) ≫
      (DerivedCategory.Plus.homologyFunctor A n).map
        (G'.rightDerivedFunctorPlus.map
          (((DerivedCategory.Plus.TStructure.t (C := C)).ω₁.obj S).map f))
  rw [← Functor.map_comp, ← Functor.map_comp, τ.rightDerivedFunctorPlus.naturality]

/-- **Identity Postnikov coefficient map.** The identity on the
coefficient functor induces the identity of the original spectral object.

Source: derived here. -/
@[simp]
theorem nativeRightDerivedPostnikovCoefficientMap_id (X : DerivedCategory.Plus C) :
    nativeRightDerivedPostnikovCoefficientMap (𝟙 G) X =
      𝟙 (nativeRightDerivedPostnikovSpectralObject G X) := by
  simp only [nativeRightDerivedPostnikovCoefficientMap, NatTrans.rightDerivedFunctorPlus_id,
    Triangulated.SpectralObject.mapHomologicalFunctorCoefficientNatTrans_id]

/-- **Composition of Postnikov coefficient maps.** The maps of the
original spectral object retain composition of \(\tau\) and \(\sigma\).

Source: derived here. -/
@[simp]
theorem nativeRightDerivedPostnikovCoefficientMap_comp
    (τ : G ⟶ G') (σ : G' ⟶ G'') (X : DerivedCategory.Plus C) :
    nativeRightDerivedPostnikovCoefficientMap (τ ≫ σ) X =
      nativeRightDerivedPostnikovCoefficientMap τ X ≫
        nativeRightDerivedPostnikovCoefficientMap σ X := by
  simp only [nativeRightDerivedPostnikovCoefficientMap, NatTrans.rightDerivedFunctorPlus_comp,
    Triangulated.SpectralObject.mapHomologicalFunctorCoefficientNatTrans_comp]

/-- **Identity of the original coefficient sequence map.** The native
successor construction retains the identity on every original page.

Source: derived here. -/
@[simp]
theorem nativeRightDerivedPostnikovCoefficientSpectralSequenceMap_id
    (X : DerivedCategory.Plus C) :
    nativeRightDerivedPostnikovCoefficientSpectralSequenceMap (𝟙 G) X =
      𝟙 (nativeRightDerivedPostnikovSpectralSequence G X) := by
  simp only [nativeRightDerivedPostnikovCoefficientSpectralSequenceMap,
    nativeRightDerivedPostnikovCoefficientMap_id,
    Abelian.SpectralObject.Hom.nativeSpectralSequenceMap_id]

/-- **Composition of the original coefficient sequence maps.** The
constructed page and successor maps retain \(\tau\sigma\) on the same sequence.

Source: derived here. -/
@[simp]
theorem nativeRightDerivedPostnikovCoefficientSpectralSequenceMap_comp
    (τ : G ⟶ G') (σ : G' ⟶ G'') (X : DerivedCategory.Plus C) :
    nativeRightDerivedPostnikovCoefficientSpectralSequenceMap (τ ≫ σ) X =
      nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X ≫
        nativeRightDerivedPostnikovCoefficientSpectralSequenceMap σ X := by
  simp only [nativeRightDerivedPostnikovCoefficientSpectralSequenceMap,
    nativeRightDerivedPostnikovCoefficientMap_comp,
    Abelian.SpectralObject.Hom.nativeSpectralSequenceMap_comp]

end CategoryTheory.Functor
