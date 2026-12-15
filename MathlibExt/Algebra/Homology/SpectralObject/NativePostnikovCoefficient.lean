/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.CategoryTheory.Shift.HomologicalCompositionNaturality
public import MathlibExt.Algebra.Homology.SpectralObject.NativePostnikov
import Mathlib.Tactic

/-!
# Coefficient maps of the original native Postnikov spectral object

A shift-compatible transformation of triangulated functors induces maps
on the Postnikov spectral objects obtained by composing with the same
homological functor. The maps are the original coefficient maps on every
interval. The native composition shift sequence proves their compatibility
with every original connecting map.

Coefficient transformations and original input maps commute. Identity,
composition and coefficient isomorphisms retain these original interval
maps, and the existing page functor gives natural maps on every fixed page.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits ComposableArrows

namespace CategoryTheory.Triangulated.TStructure

universe uC vC uD vD uA vA

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C] (t : TStructure C)
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D]
  {A : Type uA} [Category.{vA} A] [Abelian A]
  {Φ Ψ : C ⥤ D} [Φ.CommShift ℤ] [Ψ.CommShift ℤ]
  [Φ.IsTriangulated] [Ψ.IsTriangulated]
  (H : D ⥤ A) [H.IsHomological] [H.ShiftSequence ℤ]
  (α : Φ ⟶ Ψ) [α.CommShift ℤ]

/-- The original coefficient transformation acts on every original
interval, with connecting-map compatibility earned from its native shift law. -/
def nativePostnikovCoefficientMap (X : C) :
    nativePostnikovSpectralObject t (Φ ⋙ H) X ⟶
      nativePostnikovSpectralObject t (Ψ ⋙ H) X where
  hom n := Functor.whiskerLeft (t.spectralObject X).ω₁
    (Functor.whiskerRight α (H.shift n))
  comm n₀ n₁ hn₁ _ _ _ f g :=
    (Functor.homologicalComposition_homologySequenceδ_coefficient
      H α ((t.spectralObject X).triangle f g) n₀ n₁ hn₁).symm

/-- The coefficient map retains precisely the original coefficient
transformation on the original two-sided interval. -/
@[simp]
theorem nativePostnikovCoefficientMap_hom_app
    (X : C) (n : ℤ) (S : ComposableArrows EInt 1) :
    ((nativePostnikovCoefficientMap t H α X).hom n).app S =
      (H.shift n).map (α.app (nativePostnikovInterval t X (S.obj 0) (S.obj 1))) := rfl

/-- Coefficient maps are natural in the original input, through its
native two-sided truncation maps. -/
@[reassoc]
theorem nativePostnikovCoefficientMap_naturality
    {X Y : C} (f : X ⟶ Y) :
    (nativePostnikovSpectralObjectFunctor t (Φ ⋙ H)).map f ≫
        nativePostnikovCoefficientMap t H α Y =
      nativePostnikovCoefficientMap t H α X ≫
        (nativePostnikovSpectralObjectFunctor t (Ψ ⋙ H)).map f := by
  apply Abelian.SpectralObject.Hom.ext
  funext n
  apply NatTrans.ext
  funext S
  simpa only [Abelian.SpectralObject.comp_hom, NatTrans.comp_app,
    nativePostnikovCoefficientMap_hom_app,
    nativePostnikovSpectralObjectFunctor_map_hom_app, Functor.comp_map,
    ← Functor.map_comp] using congrArg (H.shift n).map (α.naturality ((t.ω₁.obj S).map f))

/-- The actual interval coefficient maps form a natural transformation
of the original native spectral-object functors. -/
def nativePostnikovCoefficientNatTrans :
    nativePostnikovSpectralObjectFunctor t (Φ ⋙ H) ⟶
      nativePostnikovSpectralObjectFunctor t (Ψ ⋙ H) where
  app X := nativePostnikovCoefficientMap t H α X
  naturality f := nativePostnikovCoefficientMap_naturality t H α f

/-- The identity coefficient transformation is the identity map on
the same original Postnikov spectral object. -/
@[simp]
theorem nativePostnikovCoefficientMap_id (X : C) :
    nativePostnikovCoefficientMap t H (𝟙 Φ) X =
      𝟙 (nativePostnikovSpectralObject t (Φ ⋙ H) X) := by
  apply Abelian.SpectralObject.Hom.ext
  funext n
  apply NatTrans.ext
  funext S
  simp only [nativePostnikovCoefficientMap_hom_app, NatTrans.id_app,
    Abelian.SpectralObject.id_hom, Functor.map_id]

variable {Ω : C ⥤ D} [Ω.CommShift ℤ] [Ω.IsTriangulated]
  (β : Ψ ⟶ Ω) [β.CommShift ℤ]

/-- Coefficient composition is the composition of the original
interval maps, on the same Postnikov object. -/
@[reassoc]
theorem nativePostnikovCoefficientMap_comp (X : C) :
    nativePostnikovCoefficientMap t H (α ≫ β) X =
      nativePostnikovCoefficientMap t H α X ≫ nativePostnikovCoefficientMap t H β X := by
  apply Abelian.SpectralObject.Hom.ext
  funext n
  apply NatTrans.ext
  funext S
  simp only [nativePostnikovCoefficientMap_hom_app, NatTrans.comp_app,
    Abelian.SpectralObject.comp_hom, Functor.map_comp]

/-- The original coefficient family preserves identity natural transformations. -/
@[simp]
theorem nativePostnikovCoefficientNatTrans_id :
    nativePostnikovCoefficientNatTrans t H (𝟙 Φ) =
      𝟙 (nativePostnikovSpectralObjectFunctor t (Φ ⋙ H)) := by
  apply NatTrans.ext
  funext X
  exact nativePostnikovCoefficientMap_id t H X

/-- The original coefficient family preserves natural-transformation composition. -/
@[reassoc]
theorem nativePostnikovCoefficientNatTrans_comp :
    nativePostnikovCoefficientNatTrans t H (α ≫ β) =
      nativePostnikovCoefficientNatTrans t H α ≫ nativePostnikovCoefficientNatTrans t H β := by
  apply NatTrans.ext
  funext X
  exact nativePostnikovCoefficientMap_comp t H α β X

/-- A shift-compatible coefficient isomorphism induces an isomorphism
of the actual native Postnikov spectral-object functors. -/
def nativePostnikovCoefficientNatIso (e : Φ ≅ Ψ) [e.hom.CommShift ℤ] :
    nativePostnikovSpectralObjectFunctor t (Φ ⋙ H) ≅
      nativePostnikovSpectralObjectFunctor t (Ψ ⋙ H) where
  hom := nativePostnikovCoefficientNatTrans t H e.hom
  inv := nativePostnikovCoefficientNatTrans t H e.inv
  hom_inv_id := by
    rw [← nativePostnikovCoefficientNatTrans_comp, e.hom_inv_id,
      nativePostnikovCoefficientNatTrans_id]
  inv_hom_id := by
    rw [← nativePostnikovCoefficientNatTrans_comp, e.inv_hom_id,
      nativePostnikovCoefficientNatTrans_id]

/-- The original coefficient transformation induces a natural map on
every fixed native page through the existing page functor. -/
def nativePostnikovCoefficientPageNatTrans (r : ℤ) (hr : 2 ≤ r) :
    nativePostnikovPageFunctor t (Φ ⋙ H) r hr ⟶
      nativePostnikovPageFunctor t (Ψ ⋙ H) r hr :=
  Functor.whiskerRight (nativePostnikovCoefficientNatTrans t H α)
    (Abelian.SpectralObject.spectralObjectPageFunctor
      Abelian.SpectralObject.coreE₂Cohomological r hr)

/-- The original coefficient identity remains the identity on every fixed page. -/
@[simp]
theorem nativePostnikovCoefficientPageNatTrans_id (r : ℤ) (hr : 2 ≤ r) :
    nativePostnikovCoefficientPageNatTrans t H (𝟙 Φ) r hr =
      𝟙 (nativePostnikovPageFunctor t (Φ ⋙ H) r hr) := by
  simp only [nativePostnikovCoefficientPageNatTrans,
    nativePostnikovCoefficientNatTrans_id, Functor.whiskerRight_id]

/-- Every fixed page retains coefficient composition through its original maps. -/
@[reassoc]
theorem nativePostnikovCoefficientPageNatTrans_comp (r : ℤ) (hr : 2 ≤ r) :
    nativePostnikovCoefficientPageNatTrans t H (α ≫ β) r hr =
      nativePostnikovCoefficientPageNatTrans t H α r hr ≫
        nativePostnikovCoefficientPageNatTrans t H β r hr := by
  simp only [nativePostnikovCoefficientPageNatTrans,
    nativePostnikovCoefficientNatTrans_comp, Functor.whiskerRight_comp]

unseal Abelian.SpectralObject.spectralSequence in
/-- The actual page-two coefficient map commutes with the original
adjacent-interval reader and the original coefficient transformation. -/
@[reassoc]
theorem nativePostnikovCoefficientPageTwoIntervalIso
    (X : C) (p q : ℤ) :
    ((nativePostnikovCoefficientPageNatTrans t H α 2 (by omega)).app X).f (p,q) ≫
        (nativePostnikovPageTwoIntervalIso t (Ψ ⋙ H) X p q).hom =
      (nativePostnikovPageTwoIntervalIso t (Φ ⋙ H) X p q).hom ≫
        (H.shift (p+q)).map (α.app (nativePostnikovInterval t X q (q+1))) := by
  exact Abelian.SpectralObject.pageMapComponent_spectralSequenceFirstPageXIso_hom
    (nativePostnikovCoefficientMap t H α X) Abelian.SpectralObject.coreE₂Cohomological
    (p,q) (q : EInt) ((q+1 : ℤ) : EInt) rfl rfl
    (p+q-1) (p+q) (p+q+1) rfl (by omega) rfl

end CategoryTheory.Triangulated.TStructure
