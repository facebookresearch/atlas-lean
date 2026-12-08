/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.MapHomologyCokernelEdge
public import MathlibExt.Algebra.Homology.ShortComplex.MapHomologyOpcycles

/-!
# Sharp criteria for the right-exact homology edge

The inclusion characteristic proves that the edge is mono exactly when
F maps the original homology inclusion to a mono. In categories with
kernels, the edge factors through the native kernel comparison for the
single map S.fromOpcycles. All other factors are earned isomorphisms.
Thus the edge is invertible exactly when F preserves that selected
kernel. Global preservation of kernels or homology is not required.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.CokernelEdge

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  (S : ShortComplex C) [S.HasHomology] [(S.map F).HasHomology]
  [PreservesColimit (parallelPair S.f 0) F]

/-- Monomorphy is equivalent to preservation of the actual homology inclusion. -/
theorem edge_mono_iff : Mono (edge F S) ↔ Mono (F.map S.homologyι) := by
  constructor
  · intro h
    letI := h
    refine ⟨fun {X} a b hab => ?_⟩
    apply (cancel_mono (edge F S)).mp
    apply (cancel_mono (S.map F).homologyι).mp
    simpa only [Category.assoc, characteristic]
      using congrArg (fun k : X ⟶ F.obj S.opcycles => k ≫ opcyclesComparison F S) hab
  · intro h
    letI := h
    refine ⟨fun {X} a b hab => ?_⟩
    apply (cancel_mono (F.map S.homologyι)).mp
    apply (cancel_mono (opcyclesComparison F S)).mp
    simpa only [Category.assoc, characteristic]
      using congrArg (fun k : X ⟶ (S.map F).homology => k ≫ (S.map F).homologyι) hab

section Kernels

variable [HasKernels C] [HasKernels D]

private def homologyCycleIso (T : ShortComplex C) [T.HasHomology] :
    T.homology ≅ kernel T.fromOpcycles :=
  IsLimit.conePointUniqueUpToIso T.homologyIsKernel (kernelIsKernel T.fromOpcycles)

private theorem homologyCycleIso_hom (T : ShortComplex C) [T.HasHomology] :
    (homologyCycleIso T).hom ≫ kernel.ι T.fromOpcycles = T.homologyι :=
  IsLimit.conePointUniqueUpToIso_hom_comp T.homologyIsKernel
    (kernelIsKernel T.fromOpcycles) WalkingParallelPair.zero

private theorem homologyCycleIso_inv (T : ShortComplex C) [T.HasHomology] :
    (homologyCycleIso T).inv ≫ T.homologyι = kernel.ι T.fromOpcycles :=
  IsLimit.conePointUniqueUpToIso_inv_comp T.homologyIsKernel
    (kernelIsKernel T.fromOpcycles) WalkingParallelPair.zero

private def targetCycleIso : kernel (F.map S.fromOpcycles) ≅ kernel (S.map F).fromOpcycles :=
  asIso (kernel.map _ _ (opcyclesComparison F S) (𝟙 _)
    (by simpa only [Category.comp_id] using (comparison_fromOpcycles F S).symm))

private theorem targetCycleIso_ι :
    (targetCycleIso F S).hom ≫ kernel.ι (S.map F).fromOpcycles =
      kernel.ι (F.map S.fromOpcycles) ≫ opcyclesComparison F S := kernel.lift_ι _ _ _

/-- The genuine edge is the native selected cycle-kernel comparison in earned coordinates. -/
private theorem edge_kernelComparison_factorization :
    edge F S = F.map (homologyCycleIso S).hom ≫ kernelComparison S.fromOpcycles F ≫
      (targetCycleIso F S).hom ≫ (homologyCycleIso (S.map F)).inv := by
  apply (cancel_mono (S.map F).homologyι).mp
  calc
    _ = F.map S.homologyι ≫ opcyclesComparison F S := characteristic F S
    _ = F.map (homologyCycleIso S).hom ≫ F.map (kernel.ι S.fromOpcycles) ≫
        opcyclesComparison F S := by
      rw [← Category.assoc, ← F.map_comp, homologyCycleIso_hom]
    _ = F.map (homologyCycleIso S).hom ≫
        (kernelComparison S.fromOpcycles F ≫ kernel.ι (F.map S.fromOpcycles)) ≫
          opcyclesComparison F S := by rw [kernelComparison_comp_ι]
    _ = F.map (homologyCycleIso S).hom ≫ kernelComparison S.fromOpcycles F ≫
        ((targetCycleIso F S).hom ≫ kernel.ι (S.map F).fromOpcycles) := by
      rw [targetCycleIso_ι]
      simp only [Category.assoc]
    _ = (F.map (homologyCycleIso S).hom ≫ kernelComparison S.fromOpcycles F ≫
        (targetCycleIso F S).hom ≫ (homologyCycleIso (S.map F)).inv) ≫
          (S.map F).homologyι := by simp only [Category.assoc, homologyCycleIso_inv]

/-- Invertibility is exactly invertibility of the corresponding native kernel comparison. -/
theorem edge_isIso_iff_kernelComparison :
    IsIso (edge F S) ↔ IsIso (kernelComparison S.fromOpcycles F) := by
  rw [edge_kernelComparison_factorization]
  simp only [isIso_comp_left_iff, isIso_comp_right_iff]

/-- The sharp isomorphism criterion uses only the single actual cycle kernel. -/
theorem edge_isIso_iff_preservesCycleKernel :
    IsIso (edge F S) ↔ PreservesLimit (parallelPair S.fromOpcycles 0) F := by
  constructor
  · intro h
    letI : IsIso (kernelComparison S.fromOpcycles F) :=
      (edge_isIso_iff_kernelComparison F S).mp h
    exact PreservesKernel.of_iso_comparison F S.fromOpcycles
  · intro h
    letI := h
    exact (edge_isIso_iff_kernelComparison F S).mpr inferInstance

end Kernels

section CanonicalExactComparison

variable [F.PreservesLeftHomologyOf S] [F.PreservesRightHomologyOf S]

/-- At full preservation, the opcycles map is the inverse native comparison. -/
theorem opcyclesComparison_eq_mapOpcyclesIso_inv :
    opcyclesComparison F S = (S.mapOpcyclesIso F).inv := by
  apply (cancel_epi (F.map S.pOpcycles)).mp
  rw [p_comparison]
  rw [← ShortComplex.pOpcycles_comp_mapOpcyclesIso_hom S F,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The minimal edge agrees with the existing canonical inverse homology isomorphism. -/
theorem edge_eq_mapHomologyIso_inv : edge F S = (S.mapHomologyIso F).inv := by
  apply (cancel_mono (S.map F).homologyι).mp
  rw [characteristic, opcyclesComparison_eq_mapOpcyclesIso_inv,
    ShortComplex.mapHomologyIso_inv_comp_homologyι]

end CanonicalExactComparison

end CategoryTheory.ShortComplex.CokernelEdge
