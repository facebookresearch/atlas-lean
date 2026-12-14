/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.KernelComparisonArrowNaturality
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ExactPostcomposition

/-!
# Exact-target transport of the original derived obstruction

An exact additive target functor carries the original comparison kernel
to the comparison kernel of the composite functor. Its native kernel and
cokernel comparisons supply these isomorphisms. The published canonical
left-derived composition isomorphism, its original-unit law and its actual
connecting-map law compute the transported boundary and cokernel reader.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.LeftDerivedDelta

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasProjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]
  (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  {X Y : C} (f : X ⟶ Y) [Epi f]

/-- The comparison of the composite is the actual composite of native comparisons. -/
@[reassoc]
theorem kernelComparison_comp_exactTarget :
    H.map (kernelComparison f F) ≫ (PreservesKernel.iso H (F.map f)).hom =
      kernelComparison f (F ⋙ H) := by
  apply (cancel_mono (kernel.ι ((F ⋙ H).map f))).1
  calc
    _ = H.map (kernelComparison f F) ≫ H.map (kernel.ι (F.map f)) := by
      rw [Category.assoc, PreservesKernel.iso_hom, kernelComparison_comp_ι]
    _ = H.map (F.map (kernel.ι f)) := by
      rw [← H.map_comp, kernelComparison_comp_ι]
    _ = _ := (kernelComparison_comp_ι f (F ⋙ H)).symm

/-- Exactness earns the transport of the original comparison obstruction. -/
def kernelComparisonTargetIso :
    H.obj (kernel (kernelComparison f F)) ≅ kernel (kernelComparison f (F ⋙ H)) :=
  PreservesKernel.iso H (kernelComparison f F) ≪≫
    kernel.mapIso (H.map (kernelComparison f F)) (kernelComparison f (F ⋙ H))
      (Iso.refl _) (PreservesKernel.iso H (F.map f))
      (by simpa only [Iso.refl_hom, id_comp] using kernelComparison_comp_exactTarget F H f)

@[reassoc (attr := simp)]
theorem kernelComparisonTargetIso_hom_ι :
    (kernelComparisonTargetIso F H f).hom ≫ kernel.ι (kernelComparison f (F ⋙ H)) =
      H.map (kernel.ι (kernelComparison f F)) := by
  simp only [kernelComparisonTargetIso, Iso.trans_hom, Category.assoc,
    kernel.mapIso_hom, kernel.map, kernel.lift_ι, kernel.lift_ι_assoc,
    Iso.refl_hom, comp_id, PreservesKernel.iso_hom, kernelComparison_comp_ι]

@[reassoc (attr := simp)]
theorem kernelComparisonTargetIso_inv_ι :
    (kernelComparisonTargetIso F H f).inv ≫ H.map (kernel.ι (kernelComparison f F)) =
      kernel.ι (kernelComparison f (F ⋙ H)) := by
  apply (cancel_epi (kernelComparisonTargetIso F H f).hom).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc, kernelComparisonTargetIso_hom_ι]

/-- The exact-target comparison transports the same original first-derived boundary. -/
@[reassoc]
theorem kernelComparisonBoundary_exactTarget :
    H.map (kernelComparisonBoundary F f) ≫ (kernelComparisonTargetIso F H f).hom =
      (F.leftDerivedCompIsoOfPreservesHomology H 1).hom.app Y ≫
        kernelComparisonBoundary (F ⋙ H) f := by
  let hS : (ShortComplex.kernelSequence f).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact f)
      (by infer_instance) (by infer_instance)
  have hd := F.leftDerivedCompIsoOfPreservesHomology_hom_LDdelta H 0
    (ShortComplex.kernelSequence f) hS
  have hu := NatTrans.congr_app
    (F.leftDerivedCompIsoOfPreservesHomology_hom_fromLeftDerivedZero H) (kernel f)
  change (F.leftDerivedCompIsoOfPreservesHomology H 0).hom.app (kernel f) ≫
      (F ⋙ H).fromLeftDerivedZero.app (kernel f) =
    H.map (F.fromLeftDerivedZero.app (kernel f)) at hu
  apply (cancel_mono (kernel.ι (kernelComparison f (F ⋙ H)))).1
  simp only [Category.assoc, kernelComparisonTargetIso_hom_ι,
    kernelComparisonBoundary_ι, kernelComparisonBoundary_ι_assoc, ← H.map_comp]
  dsimp only [kernelComparisonDelta]
  calc
    _ = H.map (LDdelta F 0 (ShortComplex.kernelSequence f) hS) ≫
        H.map (F.fromLeftDerivedZero.app (kernel f)) := H.map_comp _ _
    _ = H.map (LDdelta F 0 (ShortComplex.kernelSequence f) hS) ≫
        ((F.leftDerivedCompIsoOfPreservesHomology H 0).hom.app (kernel f) ≫
          (F ⋙ H).fromLeftDerivedZero.app (kernel f)) :=
      congrArg (fun t => H.map (LDdelta F 0 (ShortComplex.kernelSequence f) hS) ≫ t) hu.symm
    _ = (H.map (LDdelta F 0 (ShortComplex.kernelSequence f) hS) ≫
        (F.leftDerivedCompIsoOfPreservesHomology H 0).hom.app (kernel f)) ≫
          (F ⋙ H).fromLeftDerivedZero.app (kernel f) := (Category.assoc _ _ _).symm
    _ = ((F.leftDerivedCompIsoOfPreservesHomology H 1).hom.app Y ≫
        LDdelta (F ⋙ H) 0 (ShortComplex.kernelSequence f) hS) ≫
          (F ⋙ H).fromLeftDerivedZero.app (kernel f) :=
      congrArg (fun t => t ≫ (F ⋙ H).fromLeftDerivedZero.app (kernel f)) hd.symm
    _ = _ := Category.assoc _ _ _

/-- The native cokernel comparison and derived composition carry the preceding relation object. -/
def kernelComparisonTargetCokernelIso :
    H.obj (cokernel ((F.leftDerived 1).map f)) ≅
      cokernel (((F ⋙ H).leftDerived 1).map f) :=
  PreservesCokernel.iso H ((F.leftDerived 1).map f) ≪≫
    cokernel.mapIso (H.map ((F.leftDerived 1).map f)) (((F ⋙ H).leftDerived 1).map f)
      ((F.leftDerivedCompIsoOfPreservesHomology H 1).app X)
      ((F.leftDerivedCompIsoOfPreservesHomology H 1).app Y)
      ((F.leftDerivedCompIsoOfPreservesHomology H 1).hom.naturality f)

@[reassoc (attr := simp)]
theorem kernelComparisonTargetCokernelIso_π :
    H.map (cokernel.π ((F.leftDerived 1).map f)) ≫
        (kernelComparisonTargetCokernelIso F H f).hom =
      (F.leftDerivedCompIsoOfPreservesHomology H 1).hom.app Y ≫
        cokernel.π (((F ⋙ H).leftDerived 1).map f) := by
  simp only [kernelComparisonTargetCokernelIso, Iso.trans_hom, ← Category.assoc,
    PreservesCokernel.π_iso_hom, cokernel.mapIso_hom, cokernel.map, cokernel.π_desc]

/-- The transported quotient isomorphism has the actual transported boundary as its reader. -/
@[reassoc]
theorem kernelComparisonDerivedCokernelIso_exactTarget :
    H.map (kernelComparisonDerivedCokernelIso F f).hom ≫
        (kernelComparisonTargetIso F H f).hom =
      (kernelComparisonTargetCokernelIso F H f).hom ≫
        (kernelComparisonDerivedCokernelIso (F ⋙ H) f).hom := by
  haveI projectionEpi : Epi (H.map (cokernel.π ((F.leftDerived 1).map f))) :=
    Limits.epi_of_isColimit_cofork
      (CokernelCofork.mapIsColimit _ (cokernelIsCokernel _) H)
  apply (cancel_epi (H.map (cokernel.π ((F.leftDerived 1).map f)))).1
  simpa only [Category.assoc, ← H.map_comp,
    cokernel_π_kernelComparisonDerivedCokernelIso_hom,
    kernelComparisonTargetCokernelIso_π_assoc,
    cokernel_π_kernelComparisonDerivedCokernelIso_hom_assoc] using
    kernelComparisonBoundary_exactTarget F H f

/-- The first-derived isomorphism of a projective presentation uses the same target transport. -/
@[reassoc]
theorem kernelComparisonFirstDerivedIso_exactTarget [Projective X] :
    H.map (kernelComparisonFirstDerivedIso F f).hom ≫
        (kernelComparisonTargetIso F H f).hom =
      (F.leftDerivedCompIsoOfPreservesHomology H 1).hom.app Y ≫
        (kernelComparisonFirstDerivedIso (F ⋙ H) f).hom :=
  kernelComparisonBoundary_exactTarget F H f

section OriginalArrow

variable {X' Y' : C} (g : X' ⟶ Y') [Epi g]
  (a : X ⟶ X') (b : Y ⟶ Y') (w : f ≫ b = a ≫ g)

/-- Original-arrow maps and exact-target transport agree on the same kernel inclusion. -/
@[reassoc]
theorem kernelComparisonTargetIso_arrow :
    H.map (kernelComparisonObstructionMap F f g a b w) ≫
        (kernelComparisonTargetIso F H g).hom =
      (kernelComparisonTargetIso F H f).hom ≫
        kernelComparisonObstructionMap (F ⋙ H) f g a b w := by
  apply (cancel_mono (kernel.ι (kernelComparison g (F ⋙ H)))).1
  simp only [Category.assoc, kernelComparisonTargetIso_hom_ι,
    kernelComparisonTargetIso_hom_ι_assoc, kernelComparisonObstructionMap_ι,
    kernelComparisonObstructionMap_ι_assoc, ← H.map_comp, Functor.comp_map]

end OriginalArrow

end CategoryTheory.LeftDerivedDelta
