/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Subobject.PreservedFamilyQuotient
public import MathlibExt.CategoryTheory.Subobject.SpecificFunctorCompositionCoherence
public import MathlibExt.CategoryTheory.Subobject.BoundarySumCompositionCoherence

/-!
# Composition of the actual preserved family-quotient comparison

The first functor's constructed boundary and cycle charts identify its mapped
inclusion with the canonical mapped-family inclusion. The actual parallel-pair
isomorphism transports the second functor's specific cokernel-preservation
witness. The direct and iterated quotient maps are then determined by their
mapped projections. No comparison isomorphism or final equality is an input.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u v u' v' u'' v'' w t

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C]
  [∀ A : C, CompleteSemilatticeInf (Subobject A)]
  [∀ A : C, CompleteSemilatticeSup (Subobject A)]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
  [∀ A : D, CompleteSemilatticeInf (Subobject A)]
  [∀ A : D, CompleteSemilatticeSup (Subobject A)]
variable {T : Type u''} [Category.{v''} T] [Abelian T]
  [∀ A : T, CompleteSemilatticeInf (Subobject A)]
  [∀ A : T, CompleteSemilatticeSup (Subobject A)]
variable (F : C ⥤ D) (G : D ⥤ T) [F.Additive] [G.Additive]
variable {ι : Type w} {κ : Type t} {X : C}
variable (Z : ι → Subobject X) (B : κ → Subobject X) (h : ∀ j i, B j ≤ Z i)
variable [∀ i, PreservesLimit (parallelPair (Z i).arrow 0) F]
  [∀ j, PreservesLimit (parallelPair (B j).arrow 0) F]
  [∀ i, PreservesLimit (parallelPair (F.map (Z i).arrow) 0) G]
  [∀ j, PreservesLimit (parallelPair (F.map (B j).arrow) 0) G]
variable [PreservesLimit (WidePullbackShape.wideCospan X (fun i => (Z i : C))
    (fun i => (Z i).arrow)) F]
  [PreservesLimit (WidePullbackShape.wideCospan (F.obj X)
    (fun i => F.obj (Z i : C)) (fun i => F.map (Z i).arrow)) G]
variable [HasCoproduct (fun j => (B j : C))] [HasCoproduct (fun j => F.obj (B j : C))]
  [HasCoproduct (fun j => G.obj (F.obj (B j : C)))]
variable [PreservesColimit (Discrete.functor (fun j => (B j : C))) F]
  [PreservesColimit (Discrete.functor (fun j => F.obj (B j : C))) G]
variable [PreservesColimit (parallelPair
    (factorThruImage (Subobject.familySumMap (fun j => (B j : C)) (fun j => (B j).arrow))) 0) F]
  [PreservesLimit (parallelPair
    (image.ι (Subobject.familySumMap (fun j => (B j : C)) (fun j => (B j).arrow))) 0) F]
  [PreservesColimit (parallelPair (factorThruImage
    (Subobject.familySumMap (fun j => F.obj (B j : C)) (fun j => F.map (B j).arrow))) 0) G]
  [PreservesLimit (parallelPair (image.ι
    (Subobject.familySumMap (fun j => F.obj (B j : C)) (fun j => F.map (B j).arrow))) 0) G]

local notation "bC" => Subobject.ofLE _ _ (Subobject.sum_le_intersection B Z h)
local notation "bD" => Subobject.ofLE _ _ (mappedFamilyBoundaries_le_cycles F Z B h)
local notation "bT" => Subobject.ofLE _ _ (mappedFamilyBoundaries_le_cycles (F ⋙ G) Z B h)
local notation "zG" => preservedIntersectionIso G
  (fun i => F.obj (Z i : C)) (fun i => F.map (Z i).arrow)
local notation "bG" => preservedFamilySumIso G
  (fun j => F.obj (B j : C)) (fun j => F.map (B j).arrow)

/-- The actual first-stage inclusion diagram is identified by the two constructed family charts. -/
def familyQuotientInclusionDiagramIso : parallelPair bC 0 ⋙ F ≅ parallelPair bD 0 :=
  parallelPairIsoMk (familyBoundaryTransport F B) (familyCycleTransport F Z)
    (by simpa only [Functor.comp_map, parallelPair_map_left] using
      mappedFamilyInclusion_square F Z B h)
    (by simp only [Functor.comp_map, parallelPair_map_right, F.map_zero, zero_comp, comp_zero])

variable [PreservesColimit (parallelPair bC 0) F]
  [PreservesColimit (parallelPair bD 0) G]

private instance compositeFamilyInclusion : PreservesColimit (parallelPair bC 0) (F ⋙ G) := by
  letI : PreservesColimit (parallelPair bC 0 ⋙ F) G :=
    preservesColimit_of_iso_diagram G (familyQuotientInclusionDiagramIso F Z B h).symm
  exact comp_preservesColimit F G

private instance compositeFamilyArrow {A A' : C} (a : A ⟶ A')
    [PreservesLimit (parallelPair a 0) F]
    [PreservesLimit (parallelPair (F.map a) 0) G] :
    PreservesLimit (parallelPair a 0) (F ⋙ G) := by
  let e : parallelPair a 0 ⋙ F ≅ parallelPair (F.map a) 0 :=
    parallelPairIsoMk (Iso.refl _) (Iso.refl _)
      (by simp only [Functor.comp_map, parallelPair_map_left, Iso.refl_hom,
        Category.comp_id, Category.id_comp])
      (by simp only [Functor.comp_map, parallelPair_map_right, F.map_zero,
        Iso.refl_hom, Category.comp_id, Category.id_comp])
  letI : PreservesLimit (parallelPair a 0 ⋙ F) G := preservesLimit_of_iso_diagram G e.symm
  exact comp_preservesLimit F G

private instance compositeCycleFamily : PreservesLimit
    (WidePullbackShape.wideCospan X (fun i => (Z i : C)) (fun i => (Z i).arrow)) (F ⋙ G) := by
  letI : PreservesLimit
      (WidePullbackShape.wideCospan X (fun i => (Z i : C)) (fun i => (Z i).arrow) ⋙ F) G :=
    preservesLimit_of_iso_diagram G
      (intersectionDiagramIso F (fun i => (Z i : C)) (fun i => (Z i).arrow)).symm
  exact comp_preservesLimit F G

private instance compositeBoundaryFamily :
    PreservesColimit (Discrete.functor (fun j => (B j : C))) (F ⋙ G) := by
  letI : PreservesColimit (Discrete.functor (fun j => (B j : C)) ⋙ F) G :=
    preservesColimit_of_iso_diagram G (Discrete.compNatIsoDiscrete (fun j => (B j : C)) F).symm
  exact comp_preservesColimit F G

private instance compositeBoundaryImageFactor : PreservesColimit (parallelPair
    (factorThruImage (Subobject.familySumMap (fun j => (B j : C)) (fun j => (B j).arrow))) 0) (F ⋙ G) := by
  letI : PreservesColimit (parallelPair
      (factorThruImage (Subobject.familySumMap (fun j => (B j : C)) (fun j => (B j).arrow))) 0 ⋙ F) G :=
    preservesColimit_of_iso_diagram G
      (boundarySumEpicFactorDiagramIso F (fun j => (B j : C)) (fun j => (B j).arrow)).symm
  exact comp_preservesColimit F G

private instance compositeBoundaryImageInclusion : PreservesLimit (parallelPair
    (image.ι (Subobject.familySumMap (fun j => (B j : C)) (fun j => (B j).arrow))) 0) (F ⋙ G) := by
  letI : PreservesLimit (parallelPair
      (image.ι (Subobject.familySumMap (fun j => (B j : C)) (fun j => (B j).arrow))) 0 ⋙ F) G :=
    preservesLimit_of_iso_diagram G
      (boundarySumMonicFactorDiagramIso F (fun j => (B j : C)) (fun j => (B j).arrow)).symm
  exact comp_preservesLimit F G

/-- The second inclusion square uses the actual raw mapped families and their canonical charts. -/
lemma iteratedFamilyInclusion_square : G.map bD ≫ zG.hom = bG.hom ≫ bT := by
  apply (cancel_mono (mappedCycles (F ⋙ G) Z).arrow).1
  rw [Category.assoc, preservedIntersectionIso_base, ← G.map_comp, Subobject.ofLE_arrow,
    Category.assoc, Subobject.ofLE_arrow, preservedFamilySumIso_arrow]

/-- The second-stage quotient is assembled from one preserved native cokernel and the two family charts. -/
def iteratedFamilyQuotientSecondIso : G.obj (cokernel bD) ≅ cokernel bT :=
  PreservesCokernel.iso G bD ≪≫
    cokernel.mapIso _ _ bG zG (iteratedFamilyInclusion_square F G Z B h)

@[reassoc]
lemma iteratedFamilyQuotientSecondIso_π :
    G.map (cokernel.π bD) ≫ (iteratedFamilyQuotientSecondIso F G Z B h).hom =
      zG.hom ≫ cokernel.π bT := by
  rw [iteratedFamilyQuotientSecondIso, Iso.trans_hom, ← Category.assoc,
    PreservesCokernel.π_iso_hom]
  exact cokernel.π_desc _ _ _

private lemma familyCycleChart_comp :
    (familyCycleTransport (F ⋙ G) Z).hom = G.map (familyCycleTransport F Z).hom ≫ zG.hom := by
  simp only [familyCycleTransport, mappedCycles, Subobject.arrowIntersection, Subobject.mk_arrow]
  simpa only [Subobject.arrowIntersection, Subobject.mk_arrow] using
    preservedIntersectionIso_comp_hom F G (fun i => (Z i : C)) (fun i => (Z i).arrow)

/-- The direct and iterated family quotient maps agree by their actual mapped cokernel projections. -/
theorem preservedFamilyQuotientIso_comp_hom :
    (preservedFamilyQuotientIso (F ⋙ G) Z B h).hom =
      G.map (preservedFamilyQuotientIso F Z B h).hom ≫
        (iteratedFamilyQuotientSecondIso F G Z B h).hom := by
  have hp : Epi (G.map (F.map (cokernel.π bC)) ≫ (PreservesCokernel.iso (F ⋙ G) bC).hom) := by
    rw [PreservesCokernel.π_iso_hom]
    infer_instance
  letI : Epi (G.map (F.map (cokernel.π bC))) := (epi_comp_iff_of_isIso _ _).1 hp
  apply (cancel_epi (G.map (F.map (cokernel.π bC)))).1
  rw [preservedFamilyQuotientIso_π, ← Category.assoc, ← G.map_comp,
    preservedFamilyQuotientIso_π, G.map_comp, Category.assoc,
    iteratedFamilyQuotientSecondIso_π, familyCycleChart_comp, Category.assoc]

/-- The common direct/iterated quotient map retains the two actual cycle-chart projection factors. -/
@[reassoc]
theorem preservedFamilyQuotientIso_comp_π :
    G.map (F.map (cokernel.π bC)) ≫
        (G.map (preservedFamilyQuotientIso F Z B h).hom ≫
          (iteratedFamilyQuotientSecondIso F G Z B h).hom) =
      (G.map (familyCycleTransport F Z).hom ≫ zG.hom) ≫ cokernel.π bT := by
  rw [← preservedFamilyQuotientIso_comp_hom F G Z B h,
    preservedFamilyQuotientIso_π, familyCycleChart_comp]

end CategoryTheory.Functor
