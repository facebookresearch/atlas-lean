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

public import MathlibExt.Algebra.Homology.SBISequence.LimitTransport
public import Mathlib.CategoryTheory.Limits.Final

/-!
# Initial reindexing and coefficient coherence of SBI limits

The native limit precomposition maps assemble an SBI map from the original
limit to the reindexed limit. Initiality makes this particular map invertible.
Coefficient transport commutes with it through the native limit comparisons.

Only preservation on the original index shape is needed for the comparison
after an initial reindexing. No arbitrary inverse-limit exactness, global
reindexed preservation premise or second SBI encoding is introduced.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits

universe u v u' v' i i' j j' l l'

namespace CategoryTheory.NatSBIDiagram

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {I : Type i} [Category.{i'} I] {J : Type j} [Category.{j'} J]
  [HasLimitsOfShape I C] [HasLimitsOfShape J C]

/-- Any index functor gives the actual SBI limit map in the native precomposition direction. -/
def limitReindexMap (K : J ⥤ NatSBIDiagram (A := C)) (P : I ⥤ J) :
    limitDiagram K ⟶ limitDiagram (P ⋙ K) where
  hMap n := limit.pre (K ⋙ evalH n) P
  hcMap n := limit.pre (K ⋙ evalHC n) P
  I_naturality n := limit.map_pre (F := K ⋙ evalH n) (G := K ⋙ evalHC n)
    (α := (indexingFunctor.obj K).I n) (E := P)
  S_naturality n := limit.map_pre (F := K ⋙ evalHC (n + 2)) (G := K ⋙ evalHC n)
    (α := (indexingFunctor.obj K).S n) (E := P)
  B_naturality n := limit.map_pre (F := K ⋙ evalHC n) (G := K ⋙ evalH (n + 1))
    (α := (indexingFunctor.obj K).B n) (E := P)

/-- Reindexing follows the actual selected stage projection. -/
@[reassoc]
theorem limit_reindex_map_π (K : J ⥤ NatSBIDiagram (A := C)) (P : I ⥤ J) (r : I) :
    limitReindexMap K P ≫ πLimit (P ⋙ K) r = πLimit K (P.obj r) := by
  apply hom_ext
  · intro n; exact limit.pre_π (K ⋙ evalH n) P r
  · intro n; exact limit.pre_π (K ⋙ evalHC n) P r

/-- The actual index identity gives the identity SBI limit map. -/
@[simp]
theorem limit_reindex_id (K : J ⥤ NatSBIDiagram (A := C)) :
    limitReindexMap K (𝟭 J) = 𝟙 _ := by
  apply limit_hom_ext K
  intro r
  simpa only [Category.id_comp] using limit_reindex_map_π K (𝟭 J) r

variable {L : Type l} [Category.{l'} L] [HasLimitsOfShape L C]

/-- Successive actual index maps agree with the composite index map. -/
@[reassoc]
theorem limit_reindex_comp (K : J ⥤ NatSBIDiagram (A := C)) (P : I ⥤ J) (Q : L ⥤ I) :
    limitReindexMap K P ≫ limitReindexMap (P ⋙ K) Q = limitReindexMap K (Q ⋙ P) := by
  apply limit_hom_ext (Q ⋙ P ⋙ K)
  intro r
  rw [Category.assoc, limit_reindex_map_π, limit_reindex_map_π, limit_reindex_map_π]
  rfl

/-- Limit reindexing is natural in transformations of the actual indexed SBI diagrams. -/
@[reassoc]
theorem limit_reindex_naturality {K M : J ⥤ NatSBIDiagram (A := C)}
    (τ : K ⟶ M) (P : I ⥤ J) :
    limitFunctor.map τ ≫ limitReindexMap M P =
      limitReindexMap K P ≫ limitFunctor.map (Functor.whiskerLeft P τ) := by
  apply hom_ext
  · intro n
    exact limit.map_pre (F := K ⋙ evalH n) (G := M ⋙ evalH n)
      (α := Functor.whiskerRight τ (evalH n)) (E := P)
  · intro n
    exact limit.map_pre (F := K ⋙ evalHC n) (G := M ⋙ evalHC n)
      (α := Functor.whiskerRight τ (evalHC n)) (E := P)

/-- An independently given compatible cone follows the actual reindexed cone lift. -/
@[reassoc]
theorem limit_lift_reindex {K : J ⥤ NatSBIDiagram (A := C)}
    (s : Cone K) (P : I ⥤ J) :
    limitLift s ≫ limitReindexMap K P = limitLift (s.whisker P) := by
  apply limit_hom_ext (P ⋙ K)
  intro r
  rw [Category.assoc, limit_reindex_map_π, limit_lift_π, limit_lift_π]
  rfl

/-- Initiality turns the actual native-direction SBI reindexing map into an isomorphism. -/
def limitReindexIso (K : J ⥤ NatSBIDiagram (A := C)) (P : I ⥤ J) [P.Initial] :
    limitDiagram K ≅ limitDiagram (P ⋙ K) :=
  Hom.isoOfComponents
    (fun n => (Functor.Initial.limitIso P (K ⋙ evalH n)).symm)
    (fun n => (Functor.Initial.limitIso P (K ⋙ evalHC n)).symm)
    (limitReindexMap K P).I_naturality (limitReindexMap K P).S_naturality
    (limitReindexMap K P).B_naturality

/-- The initiality isomorphism's forward map is the actual precomposition map. -/
@[simp]
theorem limit_reindex_iso_hom (K : J ⥤ NatSBIDiagram (A := C)) (P : I ⥤ J) [P.Initial] :
    (limitReindexIso K P).hom = limitReindexMap K P := by
  apply hom_ext <;> intro n <;> rfl

/-- The forward initiality isomorphism follows the selected original stage. -/
@[reassoc]
theorem limit_reindex_iso_π (K : J ⥤ NatSBIDiagram (A := C))
    (P : I ⥤ J) [P.Initial] (r : I) :
    (limitReindexIso K P).hom ≫ πLimit (P ⋙ K) r = πLimit K (P.obj r) := by
  rw [limit_reindex_iso_hom]
  exact limit_reindex_map_π K P r

/-- The inverse initiality isomorphism follows the same actual stage projection. -/
@[reassoc]
theorem limit_reindex_iso_inv_π (K : J ⥤ NatSBIDiagram (A := C))
    (P : I ⥤ J) [P.Initial] (r : I) :
    (limitReindexIso K P).inv ≫ πLimit K (P.obj r) = πLimit (P ⋙ K) r := by
  apply (cancel_epi (limitReindexIso K P).hom).1
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp, limit_reindex_iso_π]

/-- Initiality comparisons compose in the actual precomposition direction. -/
theorem limit_reindex_iso_comp (K : J ⥤ NatSBIDiagram (A := C))
    (P : I ⥤ J) (Q : L ⥤ I) [P.Initial] [Q.Initial] :
    limitReindexIso K P ≪≫ limitReindexIso (P ⋙ K) Q = limitReindexIso K (Q ⋙ P) := by
  apply Iso.ext
  simpa only [Iso.trans_hom, limit_reindex_iso_hom] using limit_reindex_comp K P Q

section Coefficients

variable {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D]
  [HasLimitsOfShape I D] [HasLimitsOfShape J D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesLimitsOfShape J F]

/-- After an initial reindexing, coefficient transport is earned from the original
comparison and the two initiality isomorphisms; no global shape-I preservation is assumed. -/
def mapReindexedLimitIso (K : J ⥤ NatSBIDiagram (A := C)) (P : I ⥤ J) [P.Initial] :
    (mapFunctor F).obj (limitDiagram (P ⋙ K)) ≅
      limitDiagram (P ⋙ K ⋙ mapFunctor F) :=
  (mapFunctor F).mapIso (limitReindexIso K P).symm ≪≫ mapLimitIso F K ≪≫
    limitReindexIso (K ⋙ mapFunctor F) P

/-- The weak reindexed coefficient comparison follows every actual selected stage. -/
@[reassoc]
theorem map_reindexed_limit_iso_π (K : J ⥤ NatSBIDiagram (A := C))
    (P : I ⥤ J) [P.Initial] (r : I) :
    (mapReindexedLimitIso F K P).hom ≫ πLimit (P ⋙ K ⋙ mapFunctor F) r =
      (mapFunctor F).map (πLimit (P ⋙ K) r) := by
  simp only [mapReindexedLimitIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc]
  rw [limit_reindex_iso_π, map_limit_iso_π, ← Functor.map_comp,
    limit_reindex_iso_inv_π]

/-- Coefficient transport and initial reindexing commute as actual SBI maps. -/
@[reassoc]
theorem map_limit_reindex_exchange (K : J ⥤ NatSBIDiagram (A := C))
    (P : I ⥤ J) [P.Initial] :
    (mapFunctor F).map (limitReindexIso K P).hom ≫ (mapReindexedLimitIso F K P).hom =
      (mapLimitIso F K).hom ≫ (limitReindexIso (K ⋙ mapFunctor F) P).hom := by
  simp only [mapReindexedLimitIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc]
  rw [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id, Category.id_comp]

/-- The ordinary reindexed coefficient component is the native preserved-limit comparison. -/
theorem map_reindexed_limit_iso_hMap_native (K : J ⥤ NatSBIDiagram (A := C))
    (P : I ⥤ J) [P.Initial] (n : ℕ) :
    letI : PreservesLimit (P ⋙ K ⋙ evalH n) F := by infer_instance
    (mapReindexedLimitIso F K P).hom.hMap n =
      (preservesLimitIso F (P ⋙ K ⋙ evalH n)).hom := by
  letI : PreservesLimit (P ⋙ K ⋙ evalH n) F := by infer_instance
  apply limit.hom_ext
  intro r
  exact (congrArg (fun f => f.hMap n) (map_reindexed_limit_iso_π F K P r)).trans
    (preservesLimitIso_hom_π (G := F) (F := P ⋙ K ⋙ evalH n) r).symm

/-- The cyclic reindexed coefficient component is the native preserved-limit comparison. -/
theorem map_reindexed_limit_iso_hcMap_native (K : J ⥤ NatSBIDiagram (A := C))
    (P : I ⥤ J) [P.Initial] (n : ℕ) :
    letI : PreservesLimit (P ⋙ K ⋙ evalHC n) F := by infer_instance
    (mapReindexedLimitIso F K P).hom.hcMap n =
      (preservesLimitIso F (P ⋙ K ⋙ evalHC n)).hom := by
  letI : PreservesLimit (P ⋙ K ⋙ evalHC n) F := by infer_instance
  apply limit.hom_ext
  intro r
  exact (congrArg (fun f => f.hcMap n) (map_reindexed_limit_iso_π F K P r)).trans
    (preservesLimitIso_hom_π (G := F) (F := P ⋙ K ⋙ evalHC n) r).symm

/-- The original compatible cone image follows the weak reindexed coefficient comparison. -/
@[reassoc]
theorem map_reindexed_limit_lift {K : J ⥤ NatSBIDiagram (A := C)}
    (P : I ⥤ J) [P.Initial] (s : Cone (P ⋙ K)) :
    (mapFunctor F).map (limitLift s) ≫ (mapReindexedLimitIso F K P).hom =
      limitLift ((mapFunctor F).mapCone s) := by
  apply limit_hom_ext (P ⋙ K ⋙ mapFunctor F)
  intro r
  rw [Category.assoc, map_reindexed_limit_iso_π, ← Functor.map_comp,
    limit_lift_π, limit_lift_π]
  rfl

end Coefficients

end CategoryTheory.NatSBIDiagram
