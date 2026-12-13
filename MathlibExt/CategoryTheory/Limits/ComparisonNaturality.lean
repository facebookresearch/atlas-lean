/-
Copyright (c) Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Whiskering

/-!
# Coefficient naturality of native limit and colimit comparisons

The native comparison maps commute with a natural transformation between
coefficient functors. Only the three limits or colimits in the equation are
required; neither functor is assumed to preserve them. The proof keeps the
original limit projections and colimit injections.

For kernels and cokernels, preservation of zero morphisms gives the same
naturality of the native comparison maps. If the two functors preserve the
specific kernel or cokernel, their canonical isomorphisms satisfy that square.
-/

@[expose] public noncomputable section

open CategoryTheory

universe uC vC uD vD uJ vJ

namespace CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D] {F G : C ⥤ D}

/-- A coefficient transformation commutes with the native limit comparison,
without a preservation assumption on either functor. -/
@[reassoc]
theorem limit.post_naturality {J : Type uJ} [Category.{vJ} J]
    (K : J ⥤ C) (α : F ⟶ G)
    [HasLimit K] [HasLimit (K ⋙ F)] [HasLimit (K ⋙ G)] :
    limit.post K F ≫ limMap (Functor.whiskerLeft K α) =
      α.app (limit K) ≫ limit.post K G := by
  apply limit.hom_ext
  intro j
  simp only [Category.assoc, limMap_π, limit.post_π_assoc, limit.post_π,
    Functor.whiskerLeft_app]
  exact α.naturality (limit.π K j)

/-- A coefficient transformation commutes with the native colimit comparison,
without a preservation assumption on either functor. -/
@[reassoc]
theorem colimit.post_naturality {J : Type uJ} [Category.{vJ} J]
    (K : J ⥤ C) (α : F ⟶ G)
    [HasColimit K] [HasColimit (K ⋙ F)] [HasColimit (K ⋙ G)] :
    colimMap (Functor.whiskerLeft K α) ≫ colimit.post K G =
      colimit.post K F ≫ α.app (colimit K) := by
  apply colimit.hom_ext
  intro j
  simp only [Category.assoc, ι_colimMap_assoc, colimit.ι_post,
    colimit.ι_post_assoc, Functor.whiskerLeft_app]
  exact (α.naturality (colimit.ι K j)).symm

section ZeroMorphisms

variable [HasZeroMorphisms C] [HasZeroMorphisms D]
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  {X Y : C} (f : X ⟶ Y)

section Kernels

variable [HasKernel f] [HasKernel (F.map f)] [HasKernel (G.map f)]

/-- The native kernel comparison is natural in arbitrary coefficient
transformations, without kernel preservation. -/
@[reassoc]
theorem kernelComparison_naturality (α : F ⟶ G) :
    kernelComparison f F ≫
        kernel.map (F.map f) (G.map f) (α.app X) (α.app Y) (α.naturality f) =
      α.app (kernel f) ≫ kernelComparison f G := by
  apply (cancel_mono (kernel.ι (G.map f))).1
  simp only [Category.assoc, kernel.map, kernel.lift_ι,
    kernelComparison_comp_ι, kernelComparison_comp_ι_assoc]
  exact α.naturality (kernel.ι f)

/-- The canonical preserved-kernel isomorphisms commute with a coefficient
transformation when each functor preserves this specific kernel. -/
@[reassoc]
theorem PreservesKernel.iso_naturality
    [PreservesLimit (parallelPair f 0) F] [PreservesLimit (parallelPair f 0) G]
    (α : F ⟶ G) :
    (PreservesKernel.iso F f).hom ≫
        kernel.map (F.map f) (G.map f) (α.app X) (α.app Y) (α.naturality f) =
      α.app (kernel f) ≫ (PreservesKernel.iso G f).hom := by
  simpa only [PreservesKernel.iso_hom] using kernelComparison_naturality f α

end Kernels

section Cokernels

variable [HasCokernel f] [HasCokernel (F.map f)] [HasCokernel (G.map f)]

/-- The native cokernel comparison is natural in arbitrary coefficient
transformations, without cokernel preservation. -/
@[reassoc]
theorem cokernelComparison_naturality (α : F ⟶ G) :
    cokernel.map (F.map f) (G.map f) (α.app X) (α.app Y) (α.naturality f) ≫
        cokernelComparison f G =
      cokernelComparison f F ≫ α.app (cokernel f) := by
  apply (cancel_epi (cokernel.π (F.map f))).1
  simp only [Category.assoc, cokernel.map, cokernel.π_desc_assoc,
    π_comp_cokernelComparison, π_comp_cokernelComparison_assoc]
  exact (α.naturality (cokernel.π f)).symm

/-- The canonical preserved-cokernel isomorphisms commute with a coefficient
transformation when each functor preserves this specific cokernel. -/
@[reassoc]
theorem PreservesCokernel.iso_naturality
    [PreservesColimit (parallelPair f 0) F] [PreservesColimit (parallelPair f 0) G]
    (α : F ⟶ G) :
    (PreservesCokernel.iso F f).hom ≫
        cokernel.map (F.map f) (G.map f) (α.app X) (α.app Y) (α.naturality f) =
      α.app (cokernel f) ≫ (PreservesCokernel.iso G f).hom := by
  apply (cancel_mono (PreservesCokernel.iso G f).inv).1
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [PreservesCokernel.iso_inv, cokernelComparison_naturality f α,
    ← PreservesCokernel.iso_inv F f]
  exact (PreservesCokernel.iso F f).hom_inv_id_assoc (α.app (cokernel f))

end Cokernels

end ZeroMorphisms

end CategoryTheory.Limits
