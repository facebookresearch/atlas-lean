/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideFamilyComparisonExactness
public import MathlibExt.Algebra.Homology.WideJointKernelReindex
public import Mathlib.Algebra.Homology.ShortComplex.Homology

/-!
# Actual surjective equation coverage preserves native comparison-row homology

The native product reindex map is monic for surjective index coverage.
The original wide-kernel coverage map is an isomorphism. Those maps form the
actual native comparison-row morphism, so native exactness and homology
transport hold even for repeated equations. No product-reindex Iso is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w w' uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {J : Type w'}
  {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F : C ⥤ D) [Functor.PreservesZeroMorphisms F]
  {X : C} {Y : I → C} (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  (r : J → I)
  [HasWidePullback X (fun j => (K (r j)).pt) (fun j => (K (r j)).ι)]
  [HasProduct (fun i => F.obj (Y i))] [HasProduct (fun j => F.obj (Y (r j)))]

/-- Actual surjective equation coverage makes the original native product reindex monic. -/
theorem wideComparisonProductReindex_mono (hr : Function.Surjective r) :
    Mono (Pi.map' r (fun j => 𝟙 (F.obj (Y (r j))))) where
  right_cancellation a b hab := by
    apply Pi.hom_ext
    intro i
    obtain ⟨j, rfl⟩ := hr i
    have h := congrArg (fun m => m ≫ Pi.π (fun j => F.obj (Y (r j))) j) hab
    simpa only [Category.assoc, Pi.map'_comp_π, Category.comp_id] using h

/-- Original equation coverage gives the actual native kernel comparison-row map. -/
def wideKernelComparisonRowReindex (hK : ∀ i, IsLimit (K i)) :
    wideKernelComparisonRow F f K ⟶
      wideKernelComparisonRow F (fun j => f (r j)) (fun j => K (r j)) where
  τ₁ := F.map (wideJointKernelReindex f K r hK)
  τ₂ := 𝟙 (F.obj X)
  τ₃ := Pi.map' r (fun j => 𝟙 (F.obj (Y (r j))))
  comm₁₂ := by
    change F.map (wideJointKernelReindex f K r hK) ≫
      F.map (wideJointKernelι (fun j => f (r j)) (fun j => K (r j))) =
        F.map (wideJointKernelι f K) ≫ 𝟙 _
    rw [← F.map_comp, wideJointKernelReindex_ι, Category.comp_id]
  comm₂₃ := by
    change 𝟙 _ ≫ Pi.lift (fun j => F.map (f (r j))) =
      Pi.lift (fun i => F.map (f i)) ≫ Pi.map' r (fun j => 𝟙 _)
    rw [Category.id_comp]
    apply Pi.hom_ext
    intro j
    simp only [Category.assoc, Pi.map'_comp_π, Category.comp_id, Pi.lift_comp_π]

/-- Actual coverage preserves native comparison-row exactness through original epi/iso/mono maps. -/
theorem wideKernelComparisonRowReindex_exact_iff (hK : ∀ i, IsLimit (K i))
    (hr : Function.Surjective r) :
    (wideKernelComparisonRow F f K).Exact ↔
      (wideKernelComparisonRow F (fun j => f (r j)) (fun j => K (r j))).Exact := by
  letI : IsIso (wideJointKernelReindex f K r hK) :=
    inferInstanceAs (IsIso (wideJointKernelCoverIso f K r hK hr).hom)
  let a := wideKernelComparisonRowReindex F f K r hK
  letI : Epi a.τ₁ := by dsimp only [a, wideKernelComparisonRowReindex]; infer_instance
  letI : IsIso a.τ₂ := by dsimp only [a, wideKernelComparisonRowReindex]; infer_instance
  letI : Mono a.τ₃ := wideComparisonProductReindex_mono F r hr
  exact ShortComplex.exact_iff_of_epi_of_isIso_of_mono a

section Homology

variable [(wideKernelComparisonRow F f K).HasHomology]
  [(wideKernelComparisonRow F (fun j => f (r j)) (fun j => K (r j))).HasHomology]

/-- Actual surjective equation coverage earns an isomorphism of the original native row homology. -/
theorem wideKernelComparisonRowReindex_homology_isIso (hK : ∀ i, IsLimit (K i))
    (hr : Function.Surjective r) :
    IsIso (ShortComplex.homologyMap (wideKernelComparisonRowReindex F f K r hK)) := by
  letI : IsIso (wideJointKernelReindex f K r hK) :=
    inferInstanceAs (IsIso (wideJointKernelCoverIso f K r hK hr).hom)
  let a := wideKernelComparisonRowReindex F f K r hK
  letI : Epi a.τ₁ := by dsimp only [a, wideKernelComparisonRowReindex]; infer_instance
  letI : IsIso a.τ₂ := by dsimp only [a, wideKernelComparisonRowReindex]; infer_instance
  letI : Mono a.τ₃ := wideComparisonProductReindex_mono F r hr
  exact ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono a

end Homology

section EpicComparison

variable [Preadditive D]
  [HasKernel (Pi.lift (fun i => F.map (f i)))]
  [HasKernel (Pi.lift (fun j => F.map (f (r j))))]
  [(wideKernelComparisonRow F f K).HasHomology]
  [(wideKernelComparisonRow F (fun j => f (r j)) (fun j => K (r j))).HasHomology]

/-- Actual equation coverage preserves epicity of the original native family comparison. -/
theorem wideJointKernelComparison_reindex_epi_iff (hK : ∀ i, IsLimit (K i))
    (hr : Function.Surjective r) :
    Epi (wideJointKernelComparison F f K) ↔
      Epi (wideJointKernelComparison F (fun j => f (r j)) (fun j => K (r j))) :=
  (wideKernelComparisonRow_exact_iff_epi F f K).symm.trans
    ((wideKernelComparisonRowReindex_exact_iff F f K r hK hr).trans
      (wideKernelComparisonRow_exact_iff_epi F (fun j => f (r j)) (fun j => K (r j))))

end EpicComparison

end CategoryTheory.Limits.JointEquations

