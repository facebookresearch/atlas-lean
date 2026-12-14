/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.SingleInjectiveInt
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntKernelSecondFamilyReader
public import MathlibExt.Algebra.Homology.ResolutionProductTailComplexSpectralMaps

/-!
# Coefficient maps of canonical single-resolution CE models

In an abelian category whose objects are injective, the self-resolution
CE construction carries every original cochain map. Its mapped totals and
spectral sequences retain that map, including the original augmentation.
Only the single resolution column supplies the required diagonal coproducts.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe uC vC uD vD

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C] [∀ X : C, Injective X]

local notation "R" => (ExactInjectiveResolutionFunctor.self C).toProjectiveResolutionFunctor

/-- The canonical CE lift is the actual strict functor map of the original opposite complex. -/
def ofSelfBicomplexMap {A B : CochainComplex C ℤ} (f : A ⟶ B) :
    (ofSelf B).bicomplex ⟶ (ofSelf A).bicomplex :=
  R.cartanEilenbergMap ((HomologicalComplex.opFunctor C (.up ℤ)).map f.op)

/-- Identity original maps have identity canonical CE lifts. -/
@[simp]
theorem ofSelfBicomplexMap_id (A : CochainComplex C ℤ) :
    ofSelfBicomplexMap (𝟙 A) = 𝟙 (ofSelf A).bicomplex := by
  simp only [ofSelfBicomplexMap, op_id, Functor.map_id, R.cartanEilenbergMap_id]

/-- Opposite complex maps retain the actual reversed composition of the canonical lifts. -/
@[reassoc]
theorem ofSelfBicomplexMap_comp {A B E : CochainComplex C ℤ}
    (f : A ⟶ B) (g : B ⟶ E) :
    ofSelfBicomplexMap (f ≫ g) = ofSelfBicomplexMap g ≫ ofSelfBicomplexMap f := by
  simp only [ofSelfBicomplexMap, op_comp, Functor.map_comp, R.cartanEilenbergMap_comp]

/-- The canonical lift preserves the original entire-complex augmentation equation. -/
@[reassoc]
theorem ofSelfBicomplexMap_comp_aug {A B : CochainComplex C ℤ} (f : A ⟶ B) :
    colZeroMap (ofSelfBicomplexMap f) ≫ (ofSelf A).aug =
      (ofSelf B).aug ≫ (HomologicalComplex.opFunctor C (.up ℤ)).map f.op :=
  R.cartanEilenbergMap_comp_aug ((HomologicalComplex.opFunctor C (.up ℤ)).map f.op)

variable {D : Type uD} [Category.{vD} D] [Abelian D] (F : C ⥤ D) [F.Additive]

/-- The actual single-resolution mapped totals form a functor on the original complexes. -/
def ofSelfMappedTotalFunctor : CochainComplex C ℤ ⥤ CochainComplex D ℤ where
  obj A := F.rightMappedTotalInt A (ofSelf A)
  map f := (HomologicalComplex.unopFunctor D (.down ℤ)).map
    (HomologicalComplex₂.total.map
      (F.op.mapBicomplexIntFunctor.map (ofSelfBicomplexMap f)) (.down ℤ)).op
  map_id A := by
    simp only [ofSelfBicomplexMap_id, Functor.map_id, total.map_id, op_id]
  map_comp f g := by
    simp only [ofSelfBicomplexMap_comp, Functor.map_comp, total.map_comp, op_comp]

local notation "T" => ofSelfMappedTotalFunctor F

/-- The original mapped augmentation is natural under every canonical complex lift. -/
def ofSelfMappedTotalUnit : F.mapHomologicalComplex (.up ℤ) ⟶ T where
  app A := (ofSelf A).mappedProductTotalAugmentation F
  naturality {A B} f := by
    let H := F.op.mapHomologicalComplex (.down ℤ)
    let w := F.op.mapBicomplexIntFunctor.map (ofSelfBicomplexMap f)
    have h : colZeroMap w ≫ (ofSelf A).mappedAugmentation F.op =
        (ofSelf B).mappedAugmentation F.op ≫
          H.map ((HomologicalComplex.opFunctor C (.up ℤ)).map f.op) := by
      change H.map (colZeroMap (ofSelfBicomplexMap f)) ≫ H.map (ofSelf A).aug =
        H.map (ofSelf B).aug ≫
          H.map ((HomologicalComplex.opFunctor C (.up ℤ)).map f.op)
      rw [← H.map_comp, ← H.map_comp, ofSelfBicomplexMap_comp_aug]
    have ht := HomologicalComplex₂.totalAugmentationDownInt_naturality
      (K := F.op.mapBicomplexInt (ofSelf B).bicomplex) (A := H.obj B.op)
      (α := (ofSelf B).mappedAugmentation F.op)
      (β := (ofSelf A).mappedAugmentation F.op)
      (hα := fun p => (ofSelf B).mappedAugmentation_vertical_zero F.op p)
      (hβ := fun p => (ofSelf A).mappedAugmentation_vertical_zero F.op p)
      (f := w) (g := H.map ((HomologicalComplex.opFunctor C (.up ℤ)).map f.op)) (h := h)
    have hu := congrArg
      (fun k : F.op.leftMappedTotalInt (ofSelf B) ⟶ H.obj A.op =>
        (HomologicalComplex.unopFunctor D (.down ℤ)).map k.op) ht
    simpa only [op_comp, Functor.map_comp, ofSelfMappedTotalFunctor,
      mappedProductTotalAugmentation] using hu.symm

/-- The mapped total unit retains its original resolution-degree-zero coordinate. -/
@[reassoc]
theorem ofSelfMappedTotalUnit_projection (A : CochainComplex C ℤ) (p : ℤ) :
    ((ofSelfMappedTotalUnit F).app A).f p ≫ (ofSelf A).πMappedTotal F p 0 p (by simp) =
      F.map (((ofSelf A).aug.f p).unop) :=
  (ofSelf A).mappedProductTotalAugmentation_πMappedTotal_zero F p

/-- Homology of the same actual mapped totals is functorial in the original complex. -/
def ofSelfMappedHomologyFunctor (n : ℤ) : CochainComplex C ℤ ⥤ D :=
  T ⋙ HomologicalComplex.homologyFunctor D (.up ℤ) n

/-- The original total augmentation gives a natural map on every original homology degree. -/
def ofSelfMappedHomologyUnit (n : ℤ) :
    F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor D (.up ℤ) n ⟶
      ofSelfMappedHomologyFunctor F n :=
  whiskerRight (ofSelfMappedTotalUnit F) (HomologicalComplex.homologyFunctor D (.up ℤ) n)

/-- The native single-resolution spectral sequences carry the same canonical complex maps. -/
def ofSelfSpectralSequenceFunctor : CochainComplex C ℤ ⥤
    SpectralSequence D (fun r => ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1 where
  obj A := (F.op.mapBicomplexInt (ofSelf A).bicomplex).dualResolutionTailSpectralSequence
  map f := ResolutionProductTailComplexMorphism.spectralSequenceHom
    (F.op.mapBicomplexIntFunctor.map (ofSelfBicomplexMap f))
  map_id A := by
    simp only [ofSelfBicomplexMap_id, Functor.map_id,
      ResolutionProductTailComplexMorphism.spectralSequenceHom_id]
  map_comp f g := by
    simp only [ofSelfBicomplexMap_comp, Functor.map_comp,
      ResolutionProductTailComplexMorphism.spectralSequenceHom_comp]

/-- The kernel model carries the same maps through its canonical spectral isomorphism. -/
def ofSelfKernelSpectralSequenceFunctor : CochainComplex C ℤ ⥤
    SpectralSequence D (fun r => ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1 where
  obj A := (ofSelf A).secondFamilyKernelSpectralSequence F
  map {A B} f := ((ofSelf A).secondFamilyKernelSpectralSequenceIso F).inv ≫
    (ofSelfSpectralSequenceFunctor F).map f ≫
      ((ofSelf B).secondFamilyKernelSpectralSequenceIso F).hom
  map_id A := by
    simp only [Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  map_comp f g := by
    simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- The existing kernel models give a natural isomorphism of the same coefficient functors. -/
def ofSelfSpectralSequenceModelNatIso :
    ofSelfSpectralSequenceFunctor F ≅ ofSelfKernelSpectralSequenceFunctor F :=
  NatIso.ofComponents (fun A => (ofSelf A).secondFamilyKernelSpectralSequenceIso F)
    (fun {A B} f => by
      change (ofSelfSpectralSequenceFunctor F).map f ≫
          ((ofSelf B).secondFamilyKernelSpectralSequenceIso F).hom =
        ((ofSelf A).secondFamilyKernelSpectralSequenceIso F).hom ≫
          (((ofSelf A).secondFamilyKernelSpectralSequenceIso F).inv ≫
            (ofSelfSpectralSequenceFunctor F).map f ≫
              ((ofSelf B).secondFamilyKernelSpectralSequenceIso F).hom)
      simp only [Category.assoc, Iso.hom_inv_id_assoc])

end CochainComplex.InjectiveCartanEilenbergResolutionInt
