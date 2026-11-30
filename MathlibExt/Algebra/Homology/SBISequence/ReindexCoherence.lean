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

public import MathlibExt.Algebra.Homology.ConnesSBI.ExactFunctorCoherence
public import MathlibExt.Algebra.Homology.SBISequence.ColimitTransport
public import Mathlib.CategoryTheory.Limits.Final

/-!
# Reindexing and coefficient coherence for SBI colimits

An index functor gives the canonical map between colimits of the existing SBI
diagrams. A final index functor makes that map an isomorphism. Coefficient transport
commutes with these maps and with the actual stage injections.

Only colimit preservation on the original index category is needed for the final
reindexing comparison. The comparison on the reindexed diagram is earned from
finality and the native colimit maps. Exactness alone does not supply arbitrary
colimit preservation. All coefficient and indexing worlds remain independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits

universe u v u' v' u'' v'' i i' j j' l l'

namespace CategoryTheory.NatSBIDiagram

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {I : Type i} [Category.{i'} I] {J : Type j} [Category.{j'} J]
  [HasColimitsOfShape I C] [HasColimitsOfShape J C]

/-- Any index functor gives the native ordinary and cyclic colimit maps of SBI diagrams. -/
def reindexMap (K : J ⥤ NatSBIDiagram (A := C)) (P : I ⥤ J) :
    colimitDiagram (P ⋙ K) ⟶ colimitDiagram K where
  hMap n := colimit.pre (K ⋙ evalH n) P
  hcMap n := colimit.pre (K ⋙ evalHC n) P
  I_naturality n := by
    exact (colimit.pre_map (F := K ⋙ evalH n) (G := K ⋙ evalHC n)
      (α := (indexingFunctor.obj K).I n) (E := P)).symm
  S_naturality n := by
    exact (colimit.pre_map (F := K ⋙ evalHC (n + 2)) (G := K ⋙ evalHC n)
      (α := (indexingFunctor.obj K).S n) (E := P)).symm
  B_naturality n := by
    exact (colimit.pre_map (F := K ⋙ evalHC n) (G := K ⋙ evalH (n + 1))
      (α := (indexingFunctor.obj K).B n) (E := P)).symm

/-- The ordinary component of reindexing is the native colimit precomposition map. -/
@[simp]
theorem reindex_map_hMap (K : J ⥤ NatSBIDiagram (A := C)) (P : I ⥤ J) (n : ℕ) :
    (reindexMap K P).hMap n = colimit.pre (K ⋙ evalH n) P := rfl

/-- The cyclic component of reindexing is the native colimit precomposition map. -/
@[simp]
theorem reindex_map_hcMap (K : J ⥤ NatSBIDiagram (A := C)) (P : I ⥤ J) (n : ℕ) :
    (reindexMap K P).hcMap n = colimit.pre (K ⋙ evalHC n) P := rfl

/-- A reindexed stage follows the original stage selected by the index functor. -/
@[reassoc]
theorem ι_reindex_map (K : J ⥤ NatSBIDiagram (A := C)) (P : I ⥤ J) (r : I) :
    ιColimit (P ⋙ K) r ≫ reindexMap K P = ιColimit K (P.obj r) := by
  apply hom_ext
  · intro n; exact colimit.ι_pre (K ⋙ evalH n) P r
  · intro n; exact colimit.ι_pre (K ⋙ evalHC n) P r

/-- Reindexing by the identity leaves the actual colimit map unchanged. -/
@[simp]
theorem reindex_id (K : J ⥤ NatSBIDiagram (A := C)) : reindexMap K (𝟭 J) = 𝟙 _ := by
  apply hom_ext
  · intro n
    apply colimit.hom_ext
    intro r
    simp only [reindex_map_hMap, id_hMap, colimit.ι_pre, Category.comp_id]
  · intro n
    apply colimit.hom_ext
    intro r
    simp only [reindex_map_hcMap, id_hcMap, colimit.ι_pre, Category.comp_id]

variable {L : Type l} [Category.{l'} L] [HasColimitsOfShape L C]

/-- Successive index maps agree with their composite on the actual SBI colimit. -/
@[reassoc]
theorem reindex_comp (K : J ⥤ NatSBIDiagram (A := C)) (P : I ⥤ J) (Q : L ⥤ I) :
    reindexMap (P ⋙ K) Q ≫ reindexMap K P = reindexMap K (Q ⋙ P) := by
  apply hom_ext
  · intro n
    apply colimit.hom_ext
    intro r
    simp only [comp_hMap, reindex_map_hMap, Category.assoc,
      colimit.ι_pre_assoc, colimit.ι_pre]
  · intro n
    apply colimit.hom_ext
    intro r
    simp only [comp_hcMap, reindex_map_hcMap, Category.assoc,
      colimit.ι_pre_assoc, colimit.ι_pre]

/-- Reindexing is natural for actual transformations of indexed SBI diagrams. -/
@[reassoc]
theorem reindex_naturality {K M : J ⥤ NatSBIDiagram (A := C)} (τ : K ⟶ M) (P : I ⥤ J) :
    reindexMap K P ≫ colimitFunctor.map τ =
      colimitFunctor.map (Functor.whiskerLeft P τ) ≫ reindexMap M P := by
  apply hom_ext
  · intro n
    exact colimit.pre_map (F := K ⋙ evalH n) (G := M ⋙ evalH n)
      (α := Functor.whiskerRight τ (evalH n)) (E := P)
  · intro n
    exact colimit.pre_map (F := K ⋙ evalHC n) (G := M ⋙ evalHC n)
      (α := Functor.whiskerRight τ (evalHC n)) (E := P)

/-- Finality makes the canonical SBI reindexing map an isomorphism. -/
def reindexIso (K : J ⥤ NatSBIDiagram (A := C)) (P : I ⥤ J) [P.Final] :
    colimitDiagram (P ⋙ K) ≅ colimitDiagram K :=
  Hom.isoOfComponents
    (fun n => Functor.Final.colimitIso P (K ⋙ evalH n))
    (fun n => Functor.Final.colimitIso P (K ⋙ evalHC n))
    (reindexMap K P).I_naturality (reindexMap K P).S_naturality
    (reindexMap K P).B_naturality

/-- The forward finality comparison is the actual index map. -/
@[simp]
theorem reindex_iso_hom (K : J ⥤ NatSBIDiagram (A := C)) (P : I ⥤ J) [P.Final] :
    (reindexIso K P).hom = reindexMap K P := by
  apply hom_ext <;> intro n <;> rfl

/-- The finality comparison follows the selected original stage. -/
@[reassoc]
theorem ι_reindex_iso_hom (K : J ⥤ NatSBIDiagram (A := C)) (P : I ⥤ J) [P.Final] (r : I) :
    ιColimit (P ⋙ K) r ≫ (reindexIso K P).hom = ιColimit K (P.obj r) := by
  rw [reindex_iso_hom]
  exact ι_reindex_map K P r

/-- The inverse finality comparison follows the same stage into the reindexed colimit. -/
@[reassoc]
theorem ι_reindex_iso_inv (K : J ⥤ NatSBIDiagram (A := C)) (P : I ⥤ J) [P.Final] (r : I) :
    ιColimit K (P.obj r) ≫ (reindexIso K P).inv = ιColimit (P ⋙ K) r := by
  apply (cancel_mono (reindexIso K P).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ι_reindex_iso_hom]

/-- The finality comparison is natural in the indexed SBI diagram. -/
@[reassoc]
theorem reindex_iso_naturality {K M : J ⥤ NatSBIDiagram (A := C)}
    (τ : K ⟶ M) (P : I ⥤ J) [P.Final] :
    (reindexIso K P).hom ≫ colimitFunctor.map τ =
      colimitFunctor.map (Functor.whiskerLeft P τ) ≫ (reindexIso M P).hom := by
  simpa only [reindex_iso_hom] using reindex_naturality τ P

/-- The finality isomorphisms compose along the canonical index maps. -/
theorem reindex_iso_comp (K : J ⥤ NatSBIDiagram (A := C))
    (P : I ⥤ J) (Q : L ⥤ I) [P.Final] [Q.Final] :
    reindexIso (P ⋙ K) Q ≪≫ reindexIso K P = reindexIso K (Q ⋙ P) := by
  apply Iso.ext
  simp only [Iso.trans_hom, reindex_iso_hom]
  exact reindex_comp K P Q

/-- Exactness of the SBI colimit is invariant under a final change of index. -/
theorem exact_reindex_iff (K : J ⥤ NatSBIDiagram (A := C)) (P : I ⥤ J) [P.Final] :
    (colimitDiagram (P ⋙ K)).Exact ↔ (colimitDiagram K).Exact :=
  ⟨exact_of_iso (reindexIso K P), exact_of_iso (reindexIso K P).symm⟩

section CoefficientTransport

variable {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D]
  [HasColimitsOfShape I D] [HasColimitsOfShape J D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesColimitsOfShape J F]

/-- Maps from a transported SBI colimit are determined by the actual transported stage legs. -/
theorem map_colimit_hom_ext (K : J ⥤ NatSBIDiagram (A := C))
    {X : NatSBIDiagram (A := D)}
    {φ ψ : (mapFunctor F).obj (colimitDiagram K) ⟶ X}
    (h : ∀ r : J, (mapFunctor F).map (ιColimit K r) ≫ φ =
      (mapFunctor F).map (ιColimit K r) ≫ ψ) : φ = ψ := by
  apply hom_ext
  · intro n
    apply (isColimitOfPreserves F (colimit.isColimit (K ⋙ evalH n))).hom_ext
    intro r
    exact congrArg (fun f => f.hMap n) (h r)
  · intro n
    apply (isColimitOfPreserves F (colimit.isColimit (K ⋙ evalHC n))).hom_ext
    intro r
    exact congrArg (fun f => f.hcMap n) (h r)

/-- Coefficient transport on a final reindexing is earned from the original colimit
comparison and the two native finality comparisons. No shape-I preservation is assumed. -/
def mapReindexedColimitIso (K : J ⥤ NatSBIDiagram (A := C)) (P : I ⥤ J) [P.Final] :
    (mapFunctor F).obj (colimitDiagram (P ⋙ K)) ≅
      colimitDiagram (P ⋙ K ⋙ mapFunctor F) :=
  (mapFunctor F).mapIso (reindexIso K P) ≪≫ mapColimitIso F K ≪≫
    (reindexIso (K ⋙ mapFunctor F) P).symm

/-- Transport and final reindexing commute on the actual stage injections. -/
@[reassoc]
theorem map_ι_reindexed_colimit_iso (K : J ⥤ NatSBIDiagram (A := C))
    (P : I ⥤ J) [P.Final] (r : I) :
    (mapFunctor F).map (ιColimit (P ⋙ K) r) ≫ (mapReindexedColimitIso F K P).hom =
      ιColimit (P ⋙ K ⋙ mapFunctor F) r := by
  calc
    _ = (mapFunctor F).map (ιColimit (P ⋙ K) r ≫ (reindexIso K P).hom) ≫
        (mapColimitIso F K).hom ≫ (reindexIso (K ⋙ mapFunctor F) P).inv := by
      simp only [mapReindexedColimitIso, Iso.trans_hom, Functor.mapIso_hom,
        Iso.symm_hom, Functor.map_comp, Category.assoc]
    _ = (mapFunctor F).map (ιColimit K (P.obj r)) ≫ (mapColimitIso F K).hom ≫
        (reindexIso (K ⋙ mapFunctor F) P).inv := by rw [ι_reindex_iso_hom]
    _ = ιColimit (K ⋙ mapFunctor F) (P.obj r) ≫
        (reindexIso (K ⋙ mapFunctor F) P).inv := by rw [map_ι_colimit_iso_assoc]
    _ = _ := ι_reindex_iso_inv (K ⋙ mapFunctor F) P r

/-- The ordinary reindexed coefficient comparison is the native colimit comparison.
Finality earns preservation of this particular reindexed component diagram. -/
theorem map_reindexed_colimit_iso_hMap_native (K : J ⥤ NatSBIDiagram (A := C))
    (P : I ⥤ J) [P.Final] (n : ℕ) :
    letI : PreservesColimit (P ⋙ K ⋙ evalH n) F := by infer_instance
    (mapReindexedColimitIso F K P).hom.hMap n =
      (preservesColimitIso F (P ⋙ K ⋙ evalH n)).hom := by
  letI : PreservesColimit (P ⋙ K ⋙ evalH n) F := by infer_instance
  apply (isColimitOfPreserves F (colimit.isColimit (P ⋙ K ⋙ evalH n))).hom_ext
  intro r
  have h := congrArg (fun φ => φ.hMap n) (map_ι_reindexed_colimit_iso F K P r)
  change F.map (colimit.ι (P ⋙ K ⋙ evalH n) r) ≫
    (mapReindexedColimitIso F K P).hom.hMap n = colimit.ι ((P ⋙ K ⋙ evalH n) ⋙ F) r at h
  exact h.trans (ι_preservesColimitIso_hom (G := F) (F := P ⋙ K ⋙ evalH n) r).symm

/-- The cyclic reindexed coefficient comparison is the native colimit comparison. -/
theorem map_reindexed_colimit_iso_hcMap_native (K : J ⥤ NatSBIDiagram (A := C))
    (P : I ⥤ J) [P.Final] (n : ℕ) :
    letI : PreservesColimit (P ⋙ K ⋙ evalHC n) F := by infer_instance
    (mapReindexedColimitIso F K P).hom.hcMap n =
      (preservesColimitIso F (P ⋙ K ⋙ evalHC n)).hom := by
  letI : PreservesColimit (P ⋙ K ⋙ evalHC n) F := by infer_instance
  apply (isColimitOfPreserves F (colimit.isColimit (P ⋙ K ⋙ evalHC n))).hom_ext
  intro r
  have h := congrArg (fun φ => φ.hcMap n) (map_ι_reindexed_colimit_iso F K P r)
  change F.map (colimit.ι (P ⋙ K ⋙ evalHC n) r) ≫
    (mapReindexedColimitIso F K P).hom.hcMap n = colimit.ι ((P ⋙ K ⋙ evalHC n) ⋙ F) r at h
  exact h.trans (ι_preservesColimitIso_hom (G := F) (F := P ⋙ K ⋙ evalHC n) r).symm

/-- The coefficient comparison and final reindexing square commutes as an SBI map. -/
@[reassoc]
theorem map_reindexed_colimit_iso_exchange (K : J ⥤ NatSBIDiagram (A := C))
    (P : I ⥤ J) [P.Final] :
    (mapReindexedColimitIso F K P).hom ≫ (reindexIso (K ⋙ mapFunctor F) P).hom =
      (mapFunctor F).map (reindexIso K P).hom ≫ (mapColimitIso F K).hom := by
  simp only [mapReindexedColimitIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end CoefficientTransport

section CompositionColimits

variable {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D]
  {E : Type u''} [Category.{v''} E] [HasZeroMorphisms E]
  [HasColimitsOfShape J D] [HasColimitsOfShape J E]
  (F : C ⥤ D) (G : D ⥤ E) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [PreservesColimitsOfShape J F] [PreservesColimitsOfShape J G]

/-- Successive coefficient comparisons of an SBI colimit agree with the composite comparison. -/
theorem map_colimit_iso_comp (K : J ⥤ NatSBIDiagram (A := C)) :
    (mapFunctor G).mapIso (mapColimitIso F K) ≪≫ mapColimitIso G (K ⋙ mapFunctor F) =
      mapColimitIso (F ⋙ G) K := by
  apply Iso.ext
  apply map_colimit_hom_ext (F ⋙ G) K
  intro r
  change (mapFunctor G).map ((mapFunctor F).map (ιColimit K r)) ≫
      (mapFunctor G).map (mapColimitIso F K).hom ≫
      (mapColimitIso G (K ⋙ mapFunctor F)).hom = _
  calc
    _ = (mapFunctor G).map
        ((mapFunctor F).map (ιColimit K r) ≫ (mapColimitIso F K).hom) ≫
        (mapColimitIso G (K ⋙ mapFunctor F)).hom := by
      simp only [Functor.map_comp, Category.assoc]
    _ = (mapFunctor G).map (ιColimit (K ⋙ mapFunctor F) r) ≫
        (mapColimitIso G (K ⋙ mapFunctor F)).hom := by rw [map_ι_colimit_iso]
    _ = ιColimit (K ⋙ mapFunctor F ⋙ mapFunctor G) r :=
      map_ι_colimit_iso G (K ⋙ mapFunctor F) r
    _ = _ := (map_ι_colimit_iso (F ⋙ G) K r).symm

end CompositionColimits

/-- The exact coefficient identity gives the identity SBI-colimit comparison. -/
theorem map_colimit_iso_id (K : J ⥤ NatSBIDiagram (A := C)) :
    mapColimitIso (𝟭 C) K = Iso.refl (colimitDiagram K) := by
  apply Iso.ext
  apply map_colimit_hom_ext (𝟭 C) K
  intro r
  simpa only [map_functor_id, Functor.id_map, Iso.refl_hom, Category.comp_id]
    using map_ι_colimit_iso (𝟭 C) K r

end CategoryTheory.NatSBIDiagram

namespace CategoryTheory.ConnesSBIPresentation

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  {I : Type i} [Category.{i'} I] {J : Type j} [Category.{j'} J]
  [HasColimitsOfShape I C] [HasColimitsOfShape J C]
  [HasColimitsOfShape I D] [HasColimitsOfShape J D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesColimitsOfShape J F]

/-- The SBI colimit of actually mapped presentations commutes with a final change of
index. Only preservation of colimits on the original index category is an input. -/
def mapReindexedSBIColimitIso (K : J ⥤ ConnesSBIPresentation (A := C))
    (P : I ⥤ J) [P.Final] :
    (NatSBIDiagram.mapFunctor F).obj
        (NatSBIDiagram.colimitDiagram (P ⋙ K ⋙ sbiDiagramFunctor (A := C))) ≅
      NatSBIDiagram.colimitDiagram (P ⋙ K ⋙ mapFunctor F ⋙ sbiDiagramFunctor (A := D)) :=
  (NatSBIDiagram.mapFunctor F).mapIso
      (NatSBIDiagram.reindexIso (K ⋙ sbiDiagramFunctor (A := C)) P) ≪≫
    mapSBIColimitIso F K ≪≫
      (NatSBIDiagram.reindexIso
        (K ⋙ mapFunctor F ⋙ sbiDiagramFunctor (A := D)) P).symm

/-- The mapped-presentation comparison follows each actual reindexed source stage. -/
@[reassoc]
theorem map_ι_reindexed_sbi_colimit_iso (K : J ⥤ ConnesSBIPresentation (A := C))
    (P : I ⥤ J) [P.Final] (r : I) :
    (NatSBIDiagram.mapFunctor F).map
        (NatSBIDiagram.ιColimit (P ⋙ K ⋙ sbiDiagramFunctor (A := C)) r) ≫
        (mapReindexedSBIColimitIso F K P).hom =
      (sbiMapFunctorIso F (K.obj (P.obj r))).inv ≫
        NatSBIDiagram.ιColimit
          (P ⋙ K ⋙ mapFunctor F ⋙ sbiDiagramFunctor (A := D)) r := by
  calc
    _ = (NatSBIDiagram.mapFunctor F).map
        (NatSBIDiagram.ιColimit (P ⋙ K ⋙ sbiDiagramFunctor (A := C)) r ≫
          (NatSBIDiagram.reindexIso (K ⋙ sbiDiagramFunctor (A := C)) P).hom) ≫
        (mapSBIColimitIso F K).hom ≫
        (NatSBIDiagram.reindexIso
          (K ⋙ mapFunctor F ⋙ sbiDiagramFunctor (A := D)) P).inv := by
      simp only [mapReindexedSBIColimitIso, Iso.trans_hom, Functor.mapIso_hom,
        Iso.symm_hom, Functor.map_comp, Category.assoc]
    _ = (NatSBIDiagram.mapFunctor F).map
        (NatSBIDiagram.ιColimit (K ⋙ sbiDiagramFunctor (A := C)) (P.obj r)) ≫
        (mapSBIColimitIso F K).hom ≫
        (NatSBIDiagram.reindexIso
          (K ⋙ mapFunctor F ⋙ sbiDiagramFunctor (A := D)) P).inv := by
      rw [NatSBIDiagram.ι_reindex_iso_hom]
    _ = (sbiMapFunctorIso F (K.obj (P.obj r))).inv ≫
        NatSBIDiagram.ιColimit (K ⋙ mapFunctor F ⋙ sbiDiagramFunctor (A := D)) (P.obj r) ≫
        (NatSBIDiagram.reindexIso
          (K ⋙ mapFunctor F ⋙ sbiDiagramFunctor (A := D)) P).inv := by
      rw [map_ι_sbi_colimit_iso_assoc]
    _ = _ := by rw [NatSBIDiagram.ι_reindex_iso_inv]

/-- The mapped-presentation comparison and final reindexing commute as an actual SBI map. -/
@[reassoc]
theorem map_reindexed_sbi_colimit_iso_exchange (K : J ⥤ ConnesSBIPresentation (A := C))
    (P : I ⥤ J) [P.Final] :
    (mapReindexedSBIColimitIso F K P).hom ≫
        (NatSBIDiagram.reindexIso
          (K ⋙ mapFunctor F ⋙ sbiDiagramFunctor (A := D)) P).hom =
      (NatSBIDiagram.mapFunctor F).map
          (NatSBIDiagram.reindexIso (K ⋙ sbiDiagramFunctor (A := C)) P).hom ≫
        (mapSBIColimitIso F K).hom := by
  simp only [mapReindexedSBIColimitIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The actual SBI inclusion commutes with exact coefficient transport and final reindexing. -/
@[reassoc]
theorem map_reindexed_sbi_colimit_I (K : J ⥤ ConnesSBIPresentation (A := C))
    (P : I ⥤ J) [P.Final] (n : ℕ) :
    F.map ((NatSBIDiagram.colimitDiagram (P ⋙ K ⋙ sbiDiagramFunctor (A := C))).I n) ≫
        (mapReindexedSBIColimitIso F K P).hom.hcMap n =
      (mapReindexedSBIColimitIso F K P).hom.hMap n ≫
        (NatSBIDiagram.colimitDiagram
          (P ⋙ K ⋙ mapFunctor F ⋙ sbiDiagramFunctor (A := D))).I n :=
  (mapReindexedSBIColimitIso F K P).hom.I_naturality n

/-- The actual period-two SBI map commutes with coefficient transport and final reindexing. -/
@[reassoc]
theorem map_reindexed_sbi_colimit_S (K : J ⥤ ConnesSBIPresentation (A := C))
    (P : I ⥤ J) [P.Final] (n : ℕ) :
    F.map ((NatSBIDiagram.colimitDiagram (P ⋙ K ⋙ sbiDiagramFunctor (A := C))).S n) ≫
        (mapReindexedSBIColimitIso F K P).hom.hcMap n =
      (mapReindexedSBIColimitIso F K P).hom.hcMap (n + 2) ≫
        (NatSBIDiagram.colimitDiagram
          (P ⋙ K ⋙ mapFunctor F ⋙ sbiDiagramFunctor (A := D))).S n :=
  (mapReindexedSBIColimitIso F K P).hom.S_naturality n

/-- The original native connecting B map commutes with coefficient transport
and final reindexing. -/
@[reassoc]
theorem map_reindexed_sbi_colimit_B (K : J ⥤ ConnesSBIPresentation (A := C))
    (P : I ⥤ J) [P.Final] (n : ℕ) :
    F.map ((NatSBIDiagram.colimitDiagram (P ⋙ K ⋙ sbiDiagramFunctor (A := C))).B n) ≫
        (mapReindexedSBIColimitIso F K P).hom.hMap (n + 1) =
      (mapReindexedSBIColimitIso F K P).hom.hcMap n ≫
        (NatSBIDiagram.colimitDiagram
          (P ⋙ K ⋙ mapFunctor F ⋙ sbiDiagramFunctor (A := D))).B n :=
  (mapReindexedSBIColimitIso F K P).hom.B_naturality n


section CompositionColimits

variable {E : Type u''} [Category.{v''} E] [Abelian E]
  [HasColimitsOfShape J E]
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesColimitsOfShape J G]

/-- The native colimit functor carries the composition comparison of mapped presentations. -/
def sbiMapFunctorCompColimitIso (K : J ⥤ ConnesSBIPresentation (A := C)) :
    NatSBIDiagram.colimitDiagram (K ⋙ mapFunctor F ⋙ mapFunctor G ⋙ sbiDiagramFunctor (A := E)) ≅
      NatSBIDiagram.colimitDiagram (K ⋙ mapFunctor (F ⋙ G) ⋙ sbiDiagramFunctor (A := E)) :=
  NatSBIDiagram.colimitFunctor.mapIso (isoWhiskerLeft K (sbiMapFunctorCompNatIso F G))

/-- The composition comparison in the colimit follows its actual stage comparison. -/
@[reassoc]
theorem ι_sbi_mapFunctor_comp_colimit_iso (K : J ⥤ ConnesSBIPresentation (A := C)) (r : J) :
    NatSBIDiagram.ιColimit
        (K ⋙ mapFunctor F ⋙ mapFunctor G ⋙ sbiDiagramFunctor (A := E)) r ≫
        (sbiMapFunctorCompColimitIso F G K).hom =
      (sbiMapFunctorCompIso F G (K.obj r)).hom ≫
        NatSBIDiagram.ιColimit (K ⋙ mapFunctor (F ⋙ G) ⋙ sbiDiagramFunctor (A := E)) r := by
  simpa only [sbiMapFunctorCompColimitIso, Functor.mapIso_hom] using
    NatSBIDiagram.ι_colimit_map (isoWhiskerLeft K (sbiMapFunctorCompNatIso F G)).hom r

/-- The two successive mapped-presentation colimit comparisons agree with the
comparison for the composite exact functor after the actual composition isomorphism. -/
@[reassoc]
theorem map_sbi_colimit_iso_comp (K : J ⥤ ConnesSBIPresentation (A := C)) :
    (NatSBIDiagram.mapFunctor G).map (mapSBIColimitIso F K).hom ≫
        (mapSBIColimitIso G (K ⋙ mapFunctor F)).hom ≫
        (sbiMapFunctorCompColimitIso F G K).hom = (mapSBIColimitIso (F ⋙ G) K).hom := by
  apply NatSBIDiagram.map_colimit_hom_ext (F ⋙ G) (K ⋙ sbiDiagramFunctor (A := C))
  intro r
  calc
    _ = (NatSBIDiagram.mapFunctor G).map
        ((NatSBIDiagram.mapFunctor F).map
          (NatSBIDiagram.ιColimit (K ⋙ sbiDiagramFunctor (A := C)) r) ≫
          (mapSBIColimitIso F K).hom) ≫
        (mapSBIColimitIso G (K ⋙ mapFunctor F)).hom ≫
        (sbiMapFunctorCompColimitIso F G K).hom := by
      simp only [Functor.map_comp, Category.assoc]
    _ = (NatSBIDiagram.mapFunctor G).map
        ((sbiMapFunctorIso F (K.obj r)).inv ≫
          NatSBIDiagram.ιColimit (K ⋙ mapFunctor F ⋙ sbiDiagramFunctor (A := D)) r) ≫
        (mapSBIColimitIso G (K ⋙ mapFunctor F)).hom ≫
        (sbiMapFunctorCompColimitIso F G K).hom := by rw [map_ι_sbi_colimit_iso]
    _ = (NatSBIDiagram.mapFunctor G).map (sbiMapFunctorIso F (K.obj r)).inv ≫
        (sbiMapFunctorIso G ((mapFunctor F).obj (K.obj r))).inv ≫
        NatSBIDiagram.ιColimit
          (K ⋙ mapFunctor F ⋙ mapFunctor G ⋙ sbiDiagramFunctor (A := E)) r ≫
        (sbiMapFunctorCompColimitIso F G K).hom := by
      rw [Functor.map_comp]
      simp only [Category.assoc]
      rw [map_ι_sbi_colimit_iso_assoc]
    _ = (NatSBIDiagram.mapFunctor G).map (sbiMapFunctorIso F (K.obj r)).inv ≫
        (sbiMapFunctorIso G ((mapFunctor F).obj (K.obj r))).inv ≫
        (sbiMapFunctorCompIso F G (K.obj r)).hom ≫
        NatSBIDiagram.ιColimit
          (K ⋙ mapFunctor (F ⋙ G) ⋙ sbiDiagramFunctor (A := E)) r := by
      rw [ι_sbi_mapFunctor_comp_colimit_iso_assoc]
    _ = (sbiMapFunctorIso (F ⋙ G) (K.obj r)).inv ≫
        NatSBIDiagram.ιColimit
          (K ⋙ mapFunctor (F ⋙ G) ⋙ sbiDiagramFunctor (A := E)) r := by
      have hround :
          (NatSBIDiagram.mapFunctor G).map (sbiMapFunctorIso F (K.obj r)).inv ≫
            (NatSBIDiagram.mapFunctor G).map (sbiMapFunctorIso F (K.obj r)).hom = 𝟙 _ := by
        rw [← Functor.map_comp, Iso.inv_hom_id, Functor.map_id]
      simp only [sbiMapFunctorCompIso, Iso.trans_hom, Functor.mapIso_hom,
        Iso.symm_hom, Category.assoc]
      rw [Iso.inv_hom_id_assoc (sbiMapFunctorIso G ((mapFunctor F).obj (K.obj r)))]
      rw [← Category.assoc, hround, Category.id_comp]
    _ = _ := (map_ι_sbi_colimit_iso (F ⋙ G) K r).symm

end CompositionColimits

end CategoryTheory.ConnesSBIPresentation
