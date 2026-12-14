/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.KernelSectionTransfer
public import MathlibExt.Algebra.Homology.HomologicalComplex.HomologyKernelOfSection
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Homology of native kernel transfer between homotopic coefficient maps

The section transfer is an actual map of the original native kernels.
If the two coefficient maps are homotopic, its original homology-inclusion
reader is the first kernel's reader. Sections of both coefficient maps
then earn its canonical homology isomorphism.

The same reader proves composition coherence for successive homotopies.
Additive coefficient functors carry the actual transfer diagram to their
native kernel comparisons, and preserve the mapped homotopy and sections.
No convergence, projectivity or expected homology isomorphism is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

universe uC vC uD vD uI

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {I : Type uI} {c : ComplexShape I} {K L : HomologicalComplex C c}

/-- Actual coefficient homotopy removes the section correction on
homology, preserving the original first kernel-homology inclusion. -/
theorem kernelSectionTransfer_homology_ι
    (f g : K ⟶ L) (s : L ⟶ K) (hs : s ≫ g = 𝟙 L)
    (h : Homotopy f g) (i : I) :
    homologyMap (kernelSectionTransfer f g s hs) i ≫ homologyMap (kernel.ι g) i =
      homologyMap (kernel.ι f) i := by
  have hz : homologyMap (kernel.ι f ≫ g ≫ s) i = 0 := by
    rw [homologyMap_comp, homologyMap_comp, ← h.homologyMap_eq i,
      ← Category.assoc, ← homologyMap_comp, kernel.condition,
      homologyMap_zero, zero_comp]
  change (homologyFunctor C c i).map (kernelSectionTransfer f g s hs) ≫
    (homologyFunctor C c i).map (kernel.ι g) = (homologyFunctor C c i).map (kernel.ι f)
  rw [← Functor.map_comp, kernelSectionTransfer_ι, Functor.map_sub]
  change homologyMap (kernel.ι f) i - homologyMap (kernel.ι f ≫ g ≫ s) i = _
  rw [hz, sub_zero]

/-- Both actual sections and the original coefficient homotopy earn
the canonical comparison of the two kernel-homology objects. -/
def kernelSectionTransferHomologyIso
    (f g : K ⟶ L) (s t : L ⟶ K) (hs : s ≫ f = 𝟙 L) (ht : t ≫ g = 𝟙 L)
    (h : Homotopy f g) (i : I) : (kernel f).homology i ≅ (kernel g).homology i :=
  homologyKernelIsoOfSection f s hs i ≪≫ kernelIsoOfEq (h.homologyMap_eq i) ≪≫
    (homologyKernelIsoOfSection g t ht i).symm

/-- The earned isomorphism has the actual original kernel transfer as
its homology map, rather than a separately specified comparison map. -/
theorem kernelSectionTransferHomologyIso_hom
    (f g : K ⟶ L) (s t : L ⟶ K) (hs : s ≫ f = 𝟙 L) (ht : t ≫ g = 𝟙 L)
    (h : Homotopy f g) (i : I) :
    (kernelSectionTransferHomologyIso f g s t hs ht h i).hom =
      homologyMap (kernelSectionTransfer f g t ht) i := by
  letI : Mono (homologyMap (kernel.ι g) i) :=
    mono_homologyMap_kernel_ι_of_section g t ht i
  apply (cancel_mono (homologyMap (kernel.ι g) i)).1
  simp only [kernelSectionTransferHomologyIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, homologyKernelIsoOfSection_inv_ι, kernelIsoOfEq_hom_comp_ι,
    homologyKernelIsoOfSection_hom_ι, kernelSectionTransfer_homology_ι f g t ht h i]

/-- Thus the actual transfer is an isomorphism on native homology in every degree. -/
theorem isIso_homologyMap_kernelSectionTransfer
    (f g : K ⟶ L) (s t : L ⟶ K) (hs : s ≫ f = 𝟙 L) (ht : t ≫ g = 𝟙 L)
    (h : Homotopy f g) (i : I) : IsIso (homologyMap (kernelSectionTransfer f g t ht) i) := by
  rw [← kernelSectionTransferHomologyIso_hom f g s t hs ht h i]
  infer_instance

/-- Successive original coefficient homotopies give the same composite
homology transfer, detected by the original final kernel inclusion. -/
theorem kernelSectionTransfer_homology_comp
    (f g k : K ⟶ L) (t u : L ⟶ K) (ht : t ≫ g = 𝟙 L) (hu : u ≫ k = 𝟙 L)
    (hfg : Homotopy f g) (hgk : Homotopy g k) (i : I) :
    homologyMap (kernelSectionTransfer f g t ht) i ≫
        homologyMap (kernelSectionTransfer g k u hu) i =
      homologyMap (kernelSectionTransfer f k u hu) i := by
  letI : Mono (homologyMap (kernel.ι k) i) :=
    mono_homologyMap_kernel_ι_of_section k u hu i
  apply (cancel_mono (homologyMap (kernel.ι k) i)).1
  simp only [Category.assoc, kernelSectionTransfer_homology_ι g k u hu hgk i,
    kernelSectionTransfer_homology_ι f g t ht hfg i,
    kernelSectionTransfer_homology_ι f k u hu (hfg.trans hgk) i]

variable {D : Type uD} [Category.{vD} D] [Abelian D] (Φ : C ⥤ D) [Φ.Additive]

/-- The actual coefficient-functor image of the native transfer has the
same homology square through the original native kernel comparisons. -/
theorem kernelSectionTransfer_homology_functor
    (f g : K ⟶ L) (t : L ⟶ K) (ht : t ≫ g = 𝟙 L) (i : I) :
    homologyMap ((Φ.mapHomologicalComplex c).map (kernelSectionTransfer f g t ht)) i ≫
        homologyMap (kernelComparison g (Φ.mapHomologicalComplex c)) i =
      homologyMap (kernelComparison f (Φ.mapHomologicalComplex c)) i ≫
        homologyMap (kernelSectionTransfer ((Φ.mapHomologicalComplex c).map f)
          ((Φ.mapHomologicalComplex c).map g) ((Φ.mapHomologicalComplex c).map t)
          (by rw [← Functor.map_comp, ht, Functor.map_id])) i := by
  have hm := congrArg (fun a => homologyMap a i)
    (kernelSectionTransfer_functor f g t ht (Φ.mapHomologicalComplex c))
  simpa only [homologyMap_comp] using hm

/-- The mapped actual sections and native mapped homotopy earn the
target transfer's homology isomorphism for every additive coefficient functor. -/
theorem isIso_homologyMap_mappedKernelSectionTransfer
    (f g : K ⟶ L) (s t : L ⟶ K) (hs : s ≫ f = 𝟙 L) (ht : t ≫ g = 𝟙 L)
    (h : Homotopy f g) (i : I) :
    IsIso (homologyMap (kernelSectionTransfer ((Φ.mapHomologicalComplex c).map f)
      ((Φ.mapHomologicalComplex c).map g) ((Φ.mapHomologicalComplex c).map t)
      (by rw [← Functor.map_comp, ht, Functor.map_id])) i) :=
  isIso_homologyMap_kernelSectionTransfer
    ((Φ.mapHomologicalComplex c).map f) ((Φ.mapHomologicalComplex c).map g)
    ((Φ.mapHomologicalComplex c).map s) ((Φ.mapHomologicalComplex c).map t)
    (by rw [← Functor.map_comp, hs, Functor.map_id])
    (by rw [← Functor.map_comp, ht, Functor.map_id]) (Φ.mapHomotopy h) i

end HomologicalComplex
