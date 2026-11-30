/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.ConnesSBI.ExactFunctor
public import MathlibExt.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Coherence of exact-functor SBI transport

The SBI diagram of a presentation mapped twice is compared with the diagram mapped
by the composite functor. The comparison uses the existing exact-functor SBI maps.
Its ordinary and cyclic components are the native comparisons between the two
mapped complexes. Identity, naturality and associativity keep all coefficient
category and morphism universes independent.

No connecting square is an input: each comparison preserves the actual I, S and
native connecting B maps because it is a morphism of the existing SBI diagrams.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits

universe u v u' v' u'' v'' u''' v'''

namespace CategoryTheory.NatSBIDiagram

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D]
  {E : Type u''} [Category.{v''} E] [HasZeroMorphisms E]

/-- The zero-preserving coefficient identity acts as the identity on SBI diagrams. -/
@[simp]
theorem map_functor_id : mapFunctor (𝟭 C) = 𝟭 (NatSBIDiagram (A := C)) := rfl

/-- Successive zero-preserving maps are the map of their composite functor. -/
@[simp]
theorem map_functor_comp (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] :
    mapFunctor F ⋙ mapFunctor G = mapFunctor (F ⋙ G) := rfl

end CategoryTheory.NatSBIDiagram

namespace CategoryTheory.ConnesSBIPresentation

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  {E : Type u''} [Category.{v''} E] [Abelian E]

section Composition

variable (F : C ⥤ D) (G : D ⥤ E)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Compare the SBI diagram of successively mapped presentations with the diagram
of the presentation mapped by the composite exact functor. -/
def sbiMapFunctorCompIso (P : ConnesSBIPresentation (A := C)) :
    ((mapFunctor G).obj ((mapFunctor F).obj P)).sbiDiagram ≅
      ((mapFunctor (F ⋙ G)).obj P).sbiDiagram :=
  sbiMapFunctorIso G ((mapFunctor F).obj P) ≪≫
    (NatSBIDiagram.mapFunctor G).mapIso (sbiMapFunctorIso F P) ≪≫
      (sbiMapFunctorIso (F ⋙ G) P).symm

/-- The forward ordinary component follows the two canonical homology comparisons
and the inverse comparison for the composite. -/
@[simp]
theorem sbi_mapFunctor_comp_iso_hMap (P : ConnesSBIPresentation (A := C)) (n : ℕ) :
    (sbiMapFunctorCompIso F G P).hom.hMap n =
      ((HomologicalComplex.mapHomologyFunctorIso n G).app
        ((mapFunctor F).obj P).ordinary).hom ≫
        G.map (((HomologicalComplex.mapHomologyFunctorIso n F).app P.ordinary).hom) ≫
          ((HomologicalComplex.mapHomologyFunctorIso n (F ⋙ G)).app P.ordinary).inv := rfl

/-- The forward cyclic component uses the same ordered homology comparisons on the
actual second complex of the short exact sequence. -/
@[simp]
theorem sbi_mapFunctor_comp_iso_hcMap (P : ConnesSBIPresentation (A := C)) (n : ℕ) :
    (sbiMapFunctorCompIso F G P).hom.hcMap n =
      ((HomologicalComplex.mapHomologyFunctorIso n G).app
        ((mapFunctor F).obj P).shortComplex.X₂).hom ≫
        G.map (((HomologicalComplex.mapHomologyFunctorIso n F).app P.shortComplex.X₂).hom) ≫
          ((HomologicalComplex.mapHomologyFunctorIso n (F ⋙ G)).app P.shortComplex.X₂).inv := rfl

/-- The inverse ordinary component follows the inverse comparisons in reverse order. -/
@[simp]
theorem sbi_mapFunctor_comp_iso_inv_hMap (P : ConnesSBIPresentation (A := C)) (n : ℕ) :
    (sbiMapFunctorCompIso F G P).inv.hMap n =
      ((HomologicalComplex.mapHomologyFunctorIso n (F ⋙ G)).app P.ordinary).hom ≫
        G.map (((HomologicalComplex.mapHomologyFunctorIso n F).app P.ordinary).inv) ≫
          ((HomologicalComplex.mapHomologyFunctorIso n G).app
            ((mapFunctor F).obj P).ordinary).inv := rfl

/-- The inverse cyclic component follows the inverse comparisons on the second complex. -/
@[simp]
theorem sbi_mapFunctor_comp_iso_inv_hcMap (P : ConnesSBIPresentation (A := C)) (n : ℕ) :
    (sbiMapFunctorCompIso F G P).inv.hcMap n =
      ((HomologicalComplex.mapHomologyFunctorIso n (F ⋙ G)).app P.shortComplex.X₂).hom ≫
        G.map (((HomologicalComplex.mapHomologyFunctorIso n F).app P.shortComplex.X₂).inv) ≫
          ((HomologicalComplex.mapHomologyFunctorIso n G).app
            ((mapFunctor F).obj P).shortComplex.X₂).inv := rfl

/-- The ordinary component is induced by the native complex-composition isomorphism. -/
theorem sbi_mapFunctor_comp_iso_hMap_native
    (P : ConnesSBIPresentation (A := C)) (n : ℕ) :
    (sbiMapFunctorCompIso F G P).hom.hMap n =
      HomologicalComplex.homologyMap
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
          (ComplexShape.down ℕ)).hom.app P.ordinary) n := by
  have h := (P.ordinary.sc n).mapHomologyIso_comp_hom F G
  change (((P.ordinary.sc n).map F).mapHomologyIso G).hom ≫
    G.map ((P.ordinary.sc n).mapHomologyIso F).hom ≫
      ((P.ordinary.sc n).mapHomologyIso (F ⋙ G)).inv = _
  rw [← Category.assoc, ← h, Iso.hom_inv_id]
  have he : (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
      (ComplexShape.down ℕ)).hom.app P.ordinary =
      𝟙 (((F ⋙ G).mapHomologicalComplex (ComplexShape.down ℕ)).obj P.ordinary) := by
    apply HomologicalComplex.hom_ext
    intro i
    rfl
  rw [he, HomologicalComplex.homologyMap_id]

/-- The cyclic component is induced by the native complex-composition isomorphism
on the actual cyclic complex. -/
theorem sbi_mapFunctor_comp_iso_hcMap_native
    (P : ConnesSBIPresentation (A := C)) (n : ℕ) :
    (sbiMapFunctorCompIso F G P).hom.hcMap n =
      HomologicalComplex.homologyMap
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
          (ComplexShape.down ℕ)).hom.app P.shortComplex.X₂) n := by
  have h := (P.shortComplex.X₂.sc n).mapHomologyIso_comp_hom F G
  change (((P.shortComplex.X₂.sc n).map F).mapHomologyIso G).hom ≫
    G.map ((P.shortComplex.X₂.sc n).mapHomologyIso F).hom ≫
      ((P.shortComplex.X₂.sc n).mapHomologyIso (F ⋙ G)).inv = _
  rw [← Category.assoc, ← h, Iso.hom_inv_id]
  have he : (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
      (ComplexShape.down ℕ)).hom.app P.shortComplex.X₂ =
      𝟙 (((F ⋙ G).mapHomologicalComplex (ComplexShape.down ℕ)).obj P.shortComplex.X₂) := by
    apply HomologicalComplex.hom_ext
    intro i
    rfl
  rw [he, HomologicalComplex.homologyMap_id]

/-- The actual inclusion map is coherent with exact-functor composition. -/
@[reassoc]
theorem sbi_mapFunctor_comp_I (P : ConnesSBIPresentation (A := C)) (n : ℕ) :
    ((mapFunctor G).obj ((mapFunctor F).obj P)).I n ≫
        (sbiMapFunctorCompIso F G P).hom.hcMap n =
      (sbiMapFunctorCompIso F G P).hom.hMap n ≫ ((mapFunctor (F ⋙ G)).obj P).I n :=
  (sbiMapFunctorCompIso F G P).hom.I_naturality n

/-- The actual period-two map is coherent with exact-functor composition. -/
@[reassoc]
theorem sbi_mapFunctor_comp_S (P : ConnesSBIPresentation (A := C)) (n : ℕ) :
    ((mapFunctor G).obj ((mapFunctor F).obj P)).S n ≫
        (sbiMapFunctorCompIso F G P).hom.hcMap n =
      (sbiMapFunctorCompIso F G P).hom.hcMap (n + 2) ≫
        ((mapFunctor (F ⋙ G)).obj P).S n :=
  (sbiMapFunctorCompIso F G P).hom.S_naturality n

/-- The original native connecting map is coherent with exact-functor composition. -/
@[reassoc]
theorem sbi_mapFunctor_comp_B (P : ConnesSBIPresentation (A := C)) (n : ℕ) :
    ((mapFunctor G).obj ((mapFunctor F).obj P)).B n ≫
        (sbiMapFunctorCompIso F G P).hom.hMap (n + 1) =
      (sbiMapFunctorCompIso F G P).hom.hcMap n ≫ ((mapFunctor (F ⋙ G)).obj P).B n :=
  (sbiMapFunctorCompIso F G P).hom.B_naturality n

/-- Composition coherence is natural in the original chain-level presentation map. -/
@[reassoc]
theorem sbi_mapFunctor_comp_iso_naturality
    {P Q : ConnesSBIPresentation (A := C)} (φ : P ⟶ Q) :
    sbiDiagramFunctor.map ((mapFunctor G).map ((mapFunctor F).map φ)) ≫
        (sbiMapFunctorCompIso F G Q).hom =
      (sbiMapFunctorCompIso F G P).hom ≫ sbiDiagramFunctor.map ((mapFunctor (F ⋙ G)).map φ) := by
  apply NatSBIDiagram.hom_ext
  · intro n
    simp only [NatSBIDiagram.comp_hMap, sbi_mapFunctor_comp_iso_hMap_native]
    change HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n =
      HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun f => HomologicalComplex.homologyMap f n)
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
        (ComplexShape.down ℕ)).hom.naturality φ.ordinaryMap)
  · intro n
    simp only [NatSBIDiagram.comp_hcMap, sbi_mapFunctor_comp_iso_hcMap_native]
    change HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n =
      HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun f => HomologicalComplex.homologyMap f n)
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
        (ComplexShape.down ℕ)).hom.naturality φ.shortMap.τ₂)

/-- The composition comparison is an isomorphism of functors on actual presentations. -/
def sbiMapFunctorCompNatIso :
    mapFunctor F ⋙ mapFunctor G ⋙ sbiDiagramFunctor (A := E) ≅
      mapFunctor (F ⋙ G) ⋙ sbiDiagramFunctor (A := E) :=
  NatIso.ofComponents (sbiMapFunctorCompIso F G) (sbi_mapFunctor_comp_iso_naturality F G)

end Composition

section Identity

/-- Mapping by the exact identity functor returns the original SBI diagram through
its canonical homology comparison. -/
def sbiMapFunctorIdIso (P : ConnesSBIPresentation (A := C)) :
    ((mapFunctor (𝟭 C)).obj P).sbiDiagram ≅ P.sbiDiagram := sbiMapFunctorIso (𝟭 C) P

/-- The identity comparison follows the native homology comparison on the ordinary complex. -/
@[simp]
theorem sbi_mapFunctor_id_iso_hMap (P : ConnesSBIPresentation (A := C)) (n : ℕ) :
    (sbiMapFunctorIdIso P).hom.hMap n =
      ((HomologicalComplex.mapHomologyFunctorIso n (𝟭 C)).app P.ordinary).hom := rfl

/-- The identity comparison follows the native homology comparison on the cyclic complex. -/
@[simp]
theorem sbi_mapFunctor_id_iso_hcMap (P : ConnesSBIPresentation (A := C)) (n : ℕ) :
    (sbiMapFunctorIdIso P).hom.hcMap n =
      ((HomologicalComplex.mapHomologyFunctorIso n (𝟭 C)).app P.shortComplex.X₂).hom := rfl

/-- The identity comparison is natural in genuine presentation maps. -/
@[reassoc]
theorem sbi_mapFunctor_id_iso_naturality
    {P Q : ConnesSBIPresentation (A := C)} (φ : P ⟶ Q) :
    sbiDiagramFunctor.map ((mapFunctor (𝟭 C)).map φ) ≫ (sbiMapFunctorIdIso Q).hom =
      (sbiMapFunctorIdIso P).hom ≫ sbiDiagramFunctor.map φ :=
  sbi_mapFunctor_iso_naturality (𝟭 C) φ

/-- The identity comparison is a natural isomorphism on presentation SBI diagrams. -/
def sbiMapFunctorIdNatIso :
    mapFunctor (𝟭 C) ⋙ sbiDiagramFunctor (A := C) ≅ sbiDiagramFunctor (A := C) :=
  NatIso.ofComponents sbiMapFunctorIdIso sbi_mapFunctor_id_iso_naturality

end Identity

section Units

variable (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Inserting an identity before an exact functor gives the identity transport triangle. -/
theorem sbi_mapFunctor_comp_left_identity (P : ConnesSBIPresentation (A := C)) :
    (sbiMapFunctorCompIso (𝟭 C) F P).hom =
      (sbiMapFunctorIso F ((mapFunctor (𝟭 C)).obj P)).hom ≫
        (NatSBIDiagram.mapFunctor F).map (sbiMapFunctorIdIso P).hom ≫
          (sbiMapFunctorIso F P).inv := rfl

/-- Inserting an identity after an exact functor gives the other identity transport triangle. -/
theorem sbi_mapFunctor_comp_right_identity (P : ConnesSBIPresentation (A := C)) :
    (sbiMapFunctorCompIso F (𝟭 D) P).hom =
      (sbiMapFunctorIdIso ((mapFunctor F).obj P)).hom ≫
        (sbiMapFunctorIso F P).hom ≫ (sbiMapFunctorIso F P).inv := rfl

end Units

section Associativity

variable (F : C ⥤ D) (G : D ⥤ E)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {B : Type u'''} [Category.{v'''} B] [Abelian B]
  (H : E ⥤ B) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- The two composition paths for three exact functors agree on the actual SBI diagram.
The second path transports the first two-functor comparison by the existing coefficient map. -/
theorem sbi_mapFunctor_comp_associativity (P : ConnesSBIPresentation (A := C)) :
    (sbiMapFunctorCompIso G H ((mapFunctor F).obj P)).hom ≫
        (sbiMapFunctorCompIso F (G ⋙ H) P).hom =
      (sbiMapFunctorIso H ((mapFunctor G).obj ((mapFunctor F).obj P))).hom ≫
        (NatSBIDiagram.mapFunctor H).map (sbiMapFunctorCompIso F G P).hom ≫
          (sbiMapFunctorIso H ((mapFunctor (F ⋙ G)).obj P)).inv ≫
            (sbiMapFunctorCompIso (F ⋙ G) H P).hom := by
  have hround :
      (NatSBIDiagram.mapFunctor H).map (sbiMapFunctorIso (F ⋙ G) P).inv ≫
        (NatSBIDiagram.mapFunctor H).map (sbiMapFunctorIso (F ⋙ G) P).hom = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id, Functor.map_id]
  simp only [sbiMapFunctorCompIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Functor.map_comp, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, reassoc_of% hround, Category.id_comp]

end Associativity

end CategoryTheory.ConnesSBIPresentation
