/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Subobject.PreservedFamilySum

/-!
# Composed boundary-sum transport through actual image-factor diagrams

The second functor preserves the boundary coproduct and the kernel/cokernel
of the canonical mapped-family image factors. The first functor's constructed
sum chart transports these witnesses to the actual mapped source factors.
This earns the composite hypotheses and identifies its sum chart with the
iterated charts. Global image preservation is never assumed.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u v u' v' u'' v'' w

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C]
  [∀ A : C, CompleteSemilatticeSup (Subobject A)]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
  [∀ A : D, CompleteSemilatticeSup (Subobject A)]
variable {T : Type u''} [Category.{v''} T] [Abelian T]
  [∀ A : T, CompleteSemilatticeSup (Subobject A)]
variable (F : C ⥤ D) (G : D ⥤ T) [F.Additive] [G.Additive]
variable {ι : Type w} {X : C} (E : ι → C) (a : ∀ i, E i ⟶ X)
  [∀ i, Mono (a i)] [HasCoproduct E] [HasCoproduct (fun i => F.obj (E i))]
  [HasCoproduct (fun i => G.obj (F.obj (E i)))]
variable [∀ i, PreservesLimit (parallelPair (a i) 0) F]
  [∀ i, PreservesLimit (parallelPair (F.map (a i)) 0) G]
variable [PreservesColimit (Discrete.functor E) F]
  [PreservesColimit (Discrete.functor (fun i => F.obj (E i))) G]
variable [PreservesColimit (parallelPair (factorThruImage (Subobject.familySumMap E a)) 0) F]
  [PreservesLimit (parallelPair (image.ι (Subobject.familySumMap E a)) 0) F]
variable [PreservesColimit (parallelPair
    (factorThruImage (Subobject.familySumMap (fun i => F.obj (E i)) (fun i => F.map (a i)))) 0) G]
  [PreservesLimit (parallelPair
    (image.ι (Subobject.familySumMap (fun i => F.obj (E i)) (fun i => F.map (a i)))) 0) G]

/-- The source-image to target-image chart is assembled from the earned family-sum chart. -/
def boundarySumFactorTransportIso :
    F.obj (image (Subobject.familySumMap E a)) ≅
      image (Subobject.familySumMap (fun i => F.obj (E i)) (fun i => F.map (a i))) :=
  (F.mapIso (Subobject.arrowSumIsoImage E a)).symm ≪≫
    preservedFamilySumIso F E a ≪≫
      Subobject.arrowSumIsoImage (fun i => F.obj (E i)) (fun i => F.map (a i))

/-- The chart identifies the two actual image-to-ambient inclusions. -/
@[reassoc]
lemma boundarySumFactorTransportIso_ι :
    (boundarySumFactorTransportIso F E a).hom ≫
        image.ι (Subobject.familySumMap (fun i => F.obj (E i)) (fun i => F.map (a i))) =
      F.map (image.ι (Subobject.familySumMap E a)) := by
  rw [boundarySumFactorTransportIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_inv, Category.assoc, Subobject.arrowSumIsoImage_arrow,
    preservedFamilySumIso_arrow, ← F.map_comp]
  congr 1
  rw [← Subobject.arrowSumIsoImage_arrow, Iso.inv_hom_id_assoc]

/-- The epic factor square uses the actual coproduct comparison, not an assumed factor identity. -/
@[reassoc]
lemma boundarySumFactorTransportIso_e :
    F.map (factorThruImage (Subobject.familySumMap E a)) ≫
        (boundarySumFactorTransportIso F E a).hom =
      (PreservesCoproduct.iso F E).hom ≫
        factorThruImage (Subobject.familySumMap (fun i => F.obj (E i)) (fun i => F.map (a i))) := by
  apply (cancel_mono
    (image.ι (Subobject.familySumMap (fun i => F.obj (E i)) (fun i => F.map (a i))))).1
  rw [Category.assoc, boundarySumFactorTransportIso_ι, ← F.map_comp, image.fac,
    Category.assoc, image.fac, ← mappedFamilySumMap_eq]

/-- Every original boundary summand keeps its actual factor-through-image coordinate. -/
@[reassoc]
lemma boundarySumFactorTransportIso_Σι (i : ι) :
    F.map (Sigma.ι E i) ≫ F.map (factorThruImage (Subobject.familySumMap E a)) ≫
        (boundarySumFactorTransportIso F E a).hom =
      Sigma.ι (fun i => F.obj (E i)) i ≫
        factorThruImage (Subobject.familySumMap (fun i => F.obj (E i)) (fun i => F.map (a i))) := by
  have hi : Sigma.ι (fun i => F.obj (E i)) i ≫ (PreservesCoproduct.iso F E).inv =
      F.map (Sigma.ι E i) := by
    simpa only [PreservesCoproduct.inv_hom] using ι_comp_sigmaComparison F E i
  rw [← hi, Category.assoc, boundarySumFactorTransportIso_e]
  simp only [Iso.inv_hom_id_assoc]

/-- The source epic-factor parallel pair, mapped by F, is isomorphic to the target epic-factor pair. -/
def boundarySumEpicFactorDiagramIso :
    parallelPair (factorThruImage (Subobject.familySumMap E a)) 0 ⋙ F ≅
      parallelPair
        (factorThruImage (Subobject.familySumMap (fun i => F.obj (E i)) (fun i => F.map (a i)))) 0 :=
  parallelPairIsoMk (PreservesCoproduct.iso F E) (boundarySumFactorTransportIso F E a)
    (by simpa only [Functor.comp_map, parallelPair_map_left] using
      boundarySumFactorTransportIso_e F E a)
    (by simp only [Functor.comp_map, parallelPair_map_right, F.map_zero, zero_comp, comp_zero])

/-- The monic-factor pair uses the same image chart and the identity of the actual ambient object. -/
def boundarySumMonicFactorDiagramIso :
    parallelPair (image.ι (Subobject.familySumMap E a)) 0 ⋙ F ≅
      parallelPair
        (image.ι (Subobject.familySumMap (fun i => F.obj (E i)) (fun i => F.map (a i)))) 0 :=
  parallelPairIsoMk (boundarySumFactorTransportIso F E a) (Iso.refl (F.obj X))
    (by simpa only [Functor.comp_map, parallelPair_map_left, Iso.refl_hom, Category.comp_id] using
      (boundarySumFactorTransportIso_ι F E a).symm)
    (by simp only [Functor.comp_map, parallelPair_map_right, F.map_zero,
      Iso.refl_hom, zero_comp, comp_zero])

private instance compositeBoundaryCoproduct :
    PreservesColimit (Discrete.functor E) (F ⋙ G) := by
  letI : PreservesColimit (Discrete.functor E ⋙ F) G :=
    preservesColimit_of_iso_diagram G (Discrete.compNatIsoDiscrete E F).symm
  exact comp_preservesColimit F G

private instance compositeBoundaryEpicFactor :
    PreservesColimit (parallelPair (factorThruImage (Subobject.familySumMap E a)) 0) (F ⋙ G) := by
  letI : PreservesColimit (parallelPair (factorThruImage (Subobject.familySumMap E a)) 0 ⋙ F) G :=
    preservesColimit_of_iso_diagram G (boundarySumEpicFactorDiagramIso F E a).symm
  exact comp_preservesColimit F G

private instance compositeBoundaryMonicFactor :
    PreservesLimit (parallelPair (image.ι (Subobject.familySumMap E a)) 0) (F ⋙ G) := by
  letI : PreservesLimit (parallelPair (image.ι (Subobject.familySumMap E a)) 0 ⋙ F) G :=
    preservesLimit_of_iso_diagram G (boundarySumMonicFactorDiagramIso F E a).symm
  exact comp_preservesLimit F G

private instance compositeBoundaryArrow (i : ι) :
    PreservesLimit (parallelPair (a i) 0) (F ⋙ G) := by
  let e : parallelPair (a i) 0 ⋙ F ≅ parallelPair (F.map (a i)) 0 :=
    parallelPairIsoMk (Iso.refl _) (Iso.refl _)
      (by simp only [Functor.comp_map, parallelPair_map_left, Iso.refl_hom,
        Category.comp_id, Category.id_comp])
      (by simp only [Functor.comp_map, parallelPair_map_right, F.map_zero,
        Iso.refl_hom, Category.comp_id, Category.id_comp])
  letI : PreservesLimit (parallelPair (a i) 0 ⋙ F) G :=
    preservesLimit_of_iso_diagram G e.symm
  exact comp_preservesLimit F G

/-- The direct composite sum chart equals the two actual successive sum charts. -/
@[reassoc]
theorem preservedFamilySumIso_comp_hom :
    (preservedFamilySumIso (F ⋙ G) E a).hom =
      G.map (preservedFamilySumIso F E a).hom ≫
        (preservedFamilySumIso G (fun i => F.obj (E i)) (fun i => F.map (a i))).hom := by
  apply (cancel_mono
    (Subobject.arrowSum (fun i => G.obj (F.obj (E i)))
      (fun i => G.map (F.map (a i)))).arrow).1
  rw [preservedFamilySumIso_arrow, Category.assoc, preservedFamilySumIso_arrow,
    ← G.map_comp, preservedFamilySumIso_arrow]

/-- The iterated boundary-sum comparison keeps the actual ambient inclusion. -/
@[reassoc]
theorem preservedFamilySumIso_comp_arrow :
    (G.map (preservedFamilySumIso F E a).hom ≫
      (preservedFamilySumIso G (fun i => F.obj (E i)) (fun i => F.map (a i))).hom) ≫
        (Subobject.arrowSum (fun i => G.obj (F.obj (E i)))
          (fun i => G.map (F.map (a i)))).arrow =
      G.map (F.map (Subobject.arrowSum E a).arrow) := by
  rw [← preservedFamilySumIso_comp_hom F G E a, preservedFamilySumIso_arrow]

end CategoryTheory.Functor
