/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SBISequence.Colimits
public import MathlibExt.Algebra.Homology.ConnesSBI.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# Coherence of SBI colimits with coefficient functors

A zero-preserving functor preserving colimits of shape J transports the actual
colimit I, S and B maps to the colimits of their transported maps. The
comparison uses the native preservesColimitNatIso on ordinary and cyclic
components of the existing NatSBIDiagram.

Preservation of shape-J colimits is explicit. Exactness alone does not
provide this property for arbitrary infinite diagrams. All category,
morphism and indexing universes are independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits

universe u v u' v' j j'

namespace CategoryTheory.NatSBIDiagram

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D]
  {J : Type j} [Category.{j'} J]
  [HasColimitsOfShape J C] [HasColimitsOfShape J D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesColimitsOfShape J F]

/-- The native coefficient-functor/colimit comparison preserves all three actual SBI maps. -/
def mapColimitIso (K : J ⥤ NatSBIDiagram (A := C)) :
    (mapFunctor F).obj (colimitDiagram K) ≅ colimitDiagram (K ⋙ mapFunctor F) :=
  Hom.isoOfComponents
    (fun n => preservesColimitIso F (K ⋙ evalH n))
    (fun n => preservesColimitIso F (K ⋙ evalHC n))
    (fun n => (preservesColimitNatIso F).hom.naturality ((indexingFunctor.obj K).I n))
    (fun n => (preservesColimitNatIso F).hom.naturality ((indexingFunctor.obj K).S n))
    (fun n => (preservesColimitNatIso F).hom.naturality ((indexingFunctor.obj K).B n))

@[simp]
theorem map_colimit_iso_hMap (K : J ⥤ NatSBIDiagram (A := C)) (n : ℕ) :
    (mapColimitIso F K).hom.hMap n = (preservesColimitIso F (K ⋙ evalH n)).hom := rfl

@[simp]
theorem map_colimit_iso_hcMap (K : J ⥤ NatSBIDiagram (A := C)) (n : ℕ) :
    (mapColimitIso F K).hom.hcMap n = (preservesColimitIso F (K ⋙ evalHC n)).hom := rfl

/-- Actual stage injections commute with the coefficient-functor SBI colimit comparison. -/
@[reassoc]
theorem map_ι_colimit_iso (K : J ⥤ NatSBIDiagram (A := C)) (j : J) :
    (mapFunctor F).map (ιColimit K j) ≫ (mapColimitIso F K).hom =
      ιColimit (K ⋙ mapFunctor F) j := by
  apply hom_ext
  · intro n
    exact ι_preservesColimitIso_hom (G := F) (F := K ⋙ evalH n) j
  · intro n
    exact ι_preservesColimitIso_hom (G := F) (F := K ⋙ evalHC n) j

/-- The SBI comparison is natural for transformations of the actual indexed SBI diagrams. -/
@[reassoc]
theorem map_colimit_iso_naturality {K L : J ⥤ NatSBIDiagram (A := C)} (τ : K ⟶ L) :
    (mapFunctor F).map (colimitFunctor.map τ) ≫ (mapColimitIso F L).hom =
      (mapColimitIso F K).hom ≫
        colimitFunctor.map (Functor.whiskerRight τ (mapFunctor F)) := by
  apply hom_ext
  · intro n
    exact (preservesColimitNatIso F).hom.naturality (Functor.whiskerRight τ (evalH n))
  · intro n
    exact (preservesColimitNatIso F).hom.naturality (Functor.whiskerRight τ (evalHC n))

/-- Zero-preserving coefficient transport commutes naturally with the SBI-colimit functor. -/
def mapColimitNatIso :
    (colimitFunctor (J := J) (C := C)) ⋙ mapFunctor F ≅
      (Functor.whiskeringRight J (NatSBIDiagram (A := C)) (NatSBIDiagram (A := D))).obj
          (mapFunctor F) ⋙ (colimitFunctor (J := J) (C := D)) :=
  NatIso.ofComponents (mapColimitIso F) (map_colimit_iso_naturality F)

/-- The coefficient functor carries the actual colimit inclusion map to its native comparison. -/
@[reassoc]
theorem map_colimit_I (K : J ⥤ NatSBIDiagram (A := C)) (n : ℕ) :
    F.map ((colimitDiagram K).I n) ≫ (preservesColimitIso F (K ⋙ evalHC n)).hom =
      (preservesColimitIso F (K ⋙ evalH n)).hom ≫ (colimitDiagram (K ⋙ mapFunctor F)).I n :=
  (mapColimitIso F K).hom.I_naturality n

/-- The coefficient functor carries actual colimit periodicity to its native comparison. -/
@[reassoc]
theorem map_colimit_S (K : J ⥤ NatSBIDiagram (A := C)) (n : ℕ) :
    F.map ((colimitDiagram K).S n) ≫ (preservesColimitIso F (K ⋙ evalHC n)).hom =
      (preservesColimitIso F (K ⋙ evalHC (n + 2))).hom ≫
        (colimitDiagram (K ⋙ mapFunctor F)).S n :=
  (mapColimitIso F K).hom.S_naturality n

/-- The coefficient functor carries the actual colimit connecting B map to its native comparison. -/
@[reassoc]
theorem map_colimit_B (K : J ⥤ NatSBIDiagram (A := C)) (n : ℕ) :
    F.map ((colimitDiagram K).B n) ≫ (preservesColimitIso F (K ⋙ evalH (n + 1))).hom =
      (preservesColimitIso F (K ⋙ evalHC n)).hom ≫ (colimitDiagram (K ⋙ mapFunctor F)).B n :=
  (mapColimitIso F K).hom.B_naturality n

end CategoryTheory.NatSBIDiagram

namespace CategoryTheory.ConnesSBIPresentation

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  {J : Type j} [Category.{j'} J]
  [HasColimitsOfShape J C] [HasColimitsOfShape J D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesColimitsOfShape J F]

/-- Applying an exact coefficient functor to the actual SBI-presentation colimit
 agrees with taking the colimit of the actually mapped presentations. -/
def mapSBIColimitIso (K : J ⥤ ConnesSBIPresentation (A := C)) :
    (NatSBIDiagram.mapFunctor F).obj
        (NatSBIDiagram.colimitDiagram (K ⋙ sbiDiagramFunctor (A := C))) ≅
      NatSBIDiagram.colimitDiagram (K ⋙ mapFunctor F ⋙ sbiDiagramFunctor (A := D)) :=
  NatSBIDiagram.mapColimitIso F (K ⋙ sbiDiagramFunctor (A := C)) ≪≫
    NatSBIDiagram.colimitFunctor.mapIso
      (isoWhiskerLeft K (sbiMapFunctorNatIso F).symm)

/-- The actual finite-stage injection commutes with exact coefficient transport
 and the canonical comparison of mapped SBI presentations. -/
@[reassoc]
theorem map_ι_sbi_colimit_iso (K : J ⥤ ConnesSBIPresentation (A := C)) (j : J) :
    (NatSBIDiagram.mapFunctor F).map
        (NatSBIDiagram.ιColimit (K ⋙ sbiDiagramFunctor (A := C)) j) ≫
        (mapSBIColimitIso F K).hom =
      (sbiMapFunctorIso F (K.obj j)).inv ≫
        NatSBIDiagram.ιColimit (K ⋙ mapFunctor F ⋙ sbiDiagramFunctor (A := D)) j := by
  change (NatSBIDiagram.mapFunctor F).map (NatSBIDiagram.ιColimit _ j) ≫
      (NatSBIDiagram.mapColimitIso F (K ⋙ sbiDiagramFunctor (A := C))).hom ≫
      NatSBIDiagram.colimitFunctor.map
        ((isoWhiskerLeft K (sbiMapFunctorNatIso F).symm).hom) = _
  rw [NatSBIDiagram.map_ι_colimit_iso_assoc, NatSBIDiagram.ι_colimit_map] <;> rfl

/-- The actual inclusion in the mapped-presentation colimit is the image
 of the original inclusion. -/
@[reassoc]
theorem map_sbi_colimit_I (K : J ⥤ ConnesSBIPresentation (A := C)) (n : ℕ) :
    F.map ((NatSBIDiagram.colimitDiagram (K ⋙ sbiDiagramFunctor (A := C))).I n) ≫
        (mapSBIColimitIso F K).hom.hcMap n =
      (mapSBIColimitIso F K).hom.hMap n ≫
        (NatSBIDiagram.colimitDiagram (K ⋙ mapFunctor F ⋙ sbiDiagramFunctor (A := D))).I n :=
  (mapSBIColimitIso F K).hom.I_naturality n

/-- The actual period-two map in the mapped-presentation colimit preserves
 its original coordinate. -/
@[reassoc]
theorem map_sbi_colimit_S (K : J ⥤ ConnesSBIPresentation (A := C)) (n : ℕ) :
    F.map ((NatSBIDiagram.colimitDiagram (K ⋙ sbiDiagramFunctor (A := C))).S n) ≫
        (mapSBIColimitIso F K).hom.hcMap n =
      (mapSBIColimitIso F K).hom.hcMap (n + 2) ≫
        (NatSBIDiagram.colimitDiagram (K ⋙ mapFunctor F ⋙ sbiDiagramFunctor (A := D))).S n :=
  (mapSBIColimitIso F K).hom.S_naturality n

/-- The actual connecting map in the mapped-presentation colimit is the image
 of the native δ-based B. -/
@[reassoc]
theorem map_sbi_colimit_B (K : J ⥤ ConnesSBIPresentation (A := C)) (n : ℕ) :
    F.map ((NatSBIDiagram.colimitDiagram (K ⋙ sbiDiagramFunctor (A := C))).B n) ≫
        (mapSBIColimitIso F K).hom.hMap (n + 1) =
      (mapSBIColimitIso F K).hom.hcMap n ≫
        (NatSBIDiagram.colimitDiagram (K ⋙ mapFunctor F ⋙ sbiDiagramFunctor (A := D))).B n :=
  (mapSBIColimitIso F K).hom.B_naturality n

end CategoryTheory.ConnesSBIPresentation
