/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Subobject.FamilySumImage
public import MathlibExt.CategoryTheory.Subobject.SpecificPreservation
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Boundary sums preserved by their actual coproduct and image-factor diagrams

The assumptions concern the family coproduct and the kernel/cokernel of its
monic/epic image factors. No global image-preservation or reflection assumption
is made. The comparison carries the actual ambient sum inclusion.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u v u' v' w

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C]
  [∀ A : C, CompleteSemilatticeSup (Subobject A)]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
  [∀ A : D, CompleteSemilatticeSup (Subobject A)]
variable (F : C ⥤ D) [F.Additive]
variable {ι : Type w} {X : C} (E : ι → C) (a : ∀ i, E i ⟶ X)
  [∀ i, Mono (a i)] [HasCoproduct E] [HasCoproduct (fun i => F.obj (E i))]
variable [∀ i, PreservesLimit (parallelPair (a i) 0) F]
variable [PreservesColimit (Discrete.functor E) F]
variable [PreservesColimit (parallelPair (factorThruImage (Subobject.familySumMap E a)) 0) F]
variable [PreservesLimit (parallelPair (image.ι (Subobject.familySumMap E a)) 0) F]

instance preservedSum_mappedFamily_mono (i : ι) : Mono (F.map (a i)) :=
  mapped_mono_of_preserved_kernel F (a i)
instance preservedSum_factor_epi : Epi (F.map (factorThruImage (Subobject.familySumMap E a))) :=
  mapped_epi_of_preserved_cokernel F _
instance preservedSum_inclusion_mono : Mono (F.map (image.ι (Subobject.familySumMap E a))) :=
  mapped_mono_of_preserved_kernel F _

/-- The preserved source image is the image of the actual mapped coproduct map. -/
def preservedFamilySumImageIso :
    F.obj (image (Subobject.familySumMap E a)) ≅ image (F.map (Subobject.familySumMap E a)) :=
  letI : StrongEpi (F.map (factorThruImage (Subobject.familySumMap E a))) :=
    strongEpi_of_epi (F.map (factorThruImage (Subobject.familySumMap E a)))
  image.isoStrongEpiMono (F.map (factorThruImage (Subobject.familySumMap E a)))
    (F.map (image.ι (Subobject.familySumMap E a))) (by rw [← F.map_comp, image.fac])

@[reassoc]
lemma preservedFamilySumImageIso_arrow :
    (preservedFamilySumImageIso F E a).hom ≫ image.ι (F.map (Subobject.familySumMap E a)) =
      F.map (image.ι (Subobject.familySumMap E a)) :=
  image.isoStrongEpiMono_hom_comp_ι _ _ _

/-- The mapped coproduct map is the target coproduct map precomposed with its native Iso. -/
lemma mappedFamilySumMap_eq :
    F.map (Subobject.familySumMap E a) =
      (PreservesCoproduct.iso F E).hom ≫
        Subobject.familySumMap (fun i => F.obj (E i)) (fun i => F.map (a i)) := by
  apply (cancel_epi (PreservesCoproduct.iso F E).inv).1
  apply Sigma.hom_ext
  intro i
  rw [Category.assoc, PreservesCoproduct.inv_hom]
  simp only [Subobject.familySumMap, Sigma.ι_desc, ← F.map_comp]

/-- The actual sum comparison is the composition of earned source image and target sum charts. -/
def preservedFamilySumIso :
    F.obj (Subobject.arrowSum E a : C) ≅
      (Subobject.arrowSum (fun i => F.obj (E i)) (fun i => F.map (a i)) : D) :=
  F.mapIso (Subobject.arrowSumIsoImage E a) ≪≫ preservedFamilySumImageIso F E a ≪≫
    (eqToIso (congrArg image (mappedFamilySumMap_eq F E a))) ≪≫
    (by
      let f := image.preComp (PreservesCoproduct.iso F E).hom
        (Subobject.familySumMap (fun i => F.obj (E i)) (fun i => F.map (a i)))
      letI : IsIso f := isIso_of_mono_of_epi f
      exact asIso f) ≪≫
    (Subobject.arrowSumIsoImage (fun i => F.obj (E i)) (fun i => F.map (a i))).symm

@[reassoc]
lemma preservedFamilySumIso_arrow :
    (preservedFamilySumIso F E a).hom ≫
        (Subobject.arrowSum (fun i => F.obj (E i)) (fun i => F.map (a i))).arrow =
      F.map (Subobject.arrowSum E a).arrow := by
  rw [preservedFamilySumIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    ← Subobject.arrowSumIsoImage_arrow, Iso.hom_inv_id_assoc,
    image.preComp_ι, preservedFamilySumImageIso_arrow, ← F.map_comp,
    Subobject.arrowSumIsoImage_arrow]

end CategoryTheory.Functor
