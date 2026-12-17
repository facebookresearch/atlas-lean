/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ConnectingCoefficientNaturality
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ExactPostcomposition

/-!
# The connecting kernel of a projective presentation

For a short exact presentation whose first two objects are projective,
any additive functor has first left-derived object equal to the kernel of
the mapped presentation arrow. The identification uses the actual native
connecting map and the degree-zero augmentation on the projective source.
It is natural in the original presentation, the coefficient functor and
exact targets. Every derived object in degree at least two is zero.

No right exactness of the coefficient functor is required here. The
degree-zero identifications follow from the projectivity of the two
original presentation objects.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.LeftDerivedDelta

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasProjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]
  (S : ShortComplex C) (hS : S.ShortExact)
  [Projective S.X₁] [Projective S.X₂]

/-- The actual connecting map followed by the projective degree-zero augmentation. -/
def projectivePresentationDelta : (F.leftDerived 1).obj S.X₃ ⟶ F.obj S.X₁ :=
  LDdelta F 0 S hS ≫ F.fromLeftDerivedZero.app S.X₁

@[reassoc (attr := simp)]
theorem projectivePresentationDelta_comp_f :
    projectivePresentationDelta F S hS ≫ F.map S.f = 0 := by
  obtain ⟨w, _⟩ := LDexact_A F 0 S hS
  simp only [projectivePresentationDelta, Category.assoc]
  rw [← F.fromLeftDerivedZero.naturality S.f, ← Category.assoc, w, zero_comp]

theorem projectivePresentationDelta_exact :
    (ShortComplex.mk (projectivePresentationDelta F S hS) (F.map S.f)
      (projectivePresentationDelta_comp_f F S hS)).Exact := by
  obtain ⟨w, h⟩ := LDexact_A F 0 S hS
  let A := ShortComplex.mk (LDdelta F 0 S hS) ((F.leftDerived 0).map S.f) w
  let B := ShortComplex.mk (projectivePresentationDelta F S hS) (F.map S.f)
    (projectivePresentationDelta_comp_f F S hS)
  let φ : A ⟶ B :=
    { τ₁ := 𝟙 _
      τ₂ := F.fromLeftDerivedZero.app S.X₁
      τ₃ := F.fromLeftDerivedZero.app S.X₂
      comm₁₂ := by simp only [A, B, projectivePresentationDelta, Category.id_comp]
      comm₂₃ := (F.fromLeftDerivedZero.naturality S.f).symm }
  haveI leftEpi : Epi φ.τ₁ := by change Epi (𝟙 _); infer_instance
  haveI middleIso : IsIso φ.τ₂ := by
    change IsIso (F.fromLeftDerivedZero.app S.X₁); infer_instance
  haveI rightMono : Mono φ.τ₃ := by
    change Mono (F.fromLeftDerivedZero.app S.X₂); infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 h

theorem projectivePresentationDelta_mono : Mono (projectivePresentationDelta F S hS) := by
  obtain ⟨_, h⟩ := LDexact_C F 0 S hS
  haveI nativeDeltaMono : Mono (LDdelta F 0 S hS) :=
    h.mono_g ((Functor.isZero_leftDerived_obj_projective_succ F 0 S.X₂).eq_of_src _ _)
  dsimp only [projectivePresentationDelta]
  infer_instance

/-- The connecting-normalized kernel identification for an actual projective presentation. -/
def projectivePresentationFirstDerivedKernelIso :
    (F.leftDerived 1).obj S.X₃ ≅ kernel (F.map S.f) := by
  let b := kernel.lift (F.map S.f) (projectivePresentationDelta F S hS)
    (projectivePresentationDelta_comp_f F S hS)
  haveI deltaMono := projectivePresentationDelta_mono F S hS
  haveI boundaryMono : Mono b := by dsimp only [b]; infer_instance
  haveI boundaryEpi : Epi b := (projectivePresentationDelta_exact F S hS).epi_kernelLift
  haveI boundaryIso : IsIso b := isIso_of_mono_of_epi _
  exact asIso b

@[reassoc (attr := simp)]
theorem projectivePresentationFirstDerivedKernelIso_hom_ι :
    (projectivePresentationFirstDerivedKernelIso F S hS).hom ≫ kernel.ι (F.map S.f) =
      projectivePresentationDelta F S hS :=
  kernel.lift_ι _ _ _

include hS in
/-- Projective presentations have no left-derived terms above degree one. -/
theorem isZero_leftDerived_projectivePresentation_succ_succ (n : ℕ) :
    IsZero ((F.leftDerived (n + 2)).obj S.X₃) := by
  obtain ⟨_, h⟩ := LDexact_C F (n + 1) S hS
  exact h.isZero_of_both_isZero
    (Functor.isZero_leftDerived_obj_projective_succ F (n + 1) S.X₂)
    (Functor.isZero_leftDerived_obj_projective_succ F n S.X₁)

section Coefficient

variable {G : C ⥤ D} [G.Additive] (α : F ⟶ G)

@[reassoc]
theorem projectivePresentationDelta_coefficient :
    (α.leftDerived 1).app S.X₃ ≫ projectivePresentationDelta G S hS =
      projectivePresentationDelta F S hS ≫ α.app S.X₁ := by
  have hd := LDdelta_naturality_coefficient α 0 S hS
  have hu := NatTrans.congr_app
    (NatTrans.fromLeftDerivedZero_naturality_functor (F := F) (G := G) α) S.X₁
  change (α.leftDerived 0).app S.X₁ ≫ G.fromLeftDerivedZero.app S.X₁ =
    F.fromLeftDerivedZero.app S.X₁ ≫ α.app S.X₁ at hu
  dsimp only [projectivePresentationDelta]
  calc
    _ = LDdelta F 0 S hS ≫ (α.leftDerived 0).app S.X₁ ≫
        G.fromLeftDerivedZero.app S.X₁ := by
      simpa only [Category.assoc] using
        congrArg (fun t => t ≫ G.fromLeftDerivedZero.app S.X₁) hd
    _ = _ := by simpa only [Category.assoc] using congrArg (fun t => LDdelta F 0 S hS ≫ t) hu

/-- Coefficients map the kernel of the original mapped presentation arrow. -/
@[reassoc]
theorem projectivePresentationFirstDerivedKernelIso_coefficient :
    (α.leftDerived 1).app S.X₃ ≫ (projectivePresentationFirstDerivedKernelIso G S hS).hom =
      (projectivePresentationFirstDerivedKernelIso F S hS).hom ≫
        kernel.map (F.map S.f) (G.map S.f) (α.app S.X₁) (α.app S.X₂) (α.naturality S.f) := by
  apply (cancel_mono (kernel.ι (G.map S.f))).1
  simpa only [Category.assoc, projectivePresentationFirstDerivedKernelIso_hom_ι,
    projectivePresentationFirstDerivedKernelIso_hom_ι_assoc, kernel.map, kernel.lift_ι,
    kernel.lift_ι_assoc] using projectivePresentationDelta_coefficient F S hS α

end Coefficient

section Presentation

variable (S' : ShortComplex C) (hS' : S'.ShortExact)
  [Projective S'.X₁] [Projective S'.X₂] (φ : S ⟶ S')

@[reassoc]
theorem projectivePresentationDelta_naturality :
    (F.leftDerived 1).map φ.τ₃ ≫ projectivePresentationDelta F S' hS' =
      projectivePresentationDelta F S hS ≫ F.map φ.τ₁ := by
  have hd := LDdelta_natural F 0 S' S φ hS' hS
  have hu := F.fromLeftDerivedZero.naturality φ.τ₁
  dsimp only [projectivePresentationDelta]
  calc
    _ = LDdelta F 0 S hS ≫ (F.leftDerived 0).map φ.τ₁ ≫
        F.fromLeftDerivedZero.app S'.X₁ := by
      simpa only [Category.assoc] using
        congrArg (fun t => t ≫ F.fromLeftDerivedZero.app S'.X₁) hd
    _ = _ := by simpa only [Category.assoc] using congrArg (fun t => LDdelta F 0 S hS ≫ t) hu

@[reassoc]
theorem projectivePresentationFirstDerivedKernelIso_naturality :
    (F.leftDerived 1).map φ.τ₃ ≫ (projectivePresentationFirstDerivedKernelIso F S' hS').hom =
      (projectivePresentationFirstDerivedKernelIso F S hS).hom ≫
        kernel.map (F.map S.f) (F.map S'.f) (F.map φ.τ₁) (F.map φ.τ₂)
          (by rw [← F.map_comp, ← φ.comm₁₂, F.map_comp]) := by
  apply (cancel_mono (kernel.ι (F.map S'.f))).1
  simpa only [Category.assoc, projectivePresentationFirstDerivedKernelIso_hom_ι,
    projectivePresentationFirstDerivedKernelIso_hom_ι_assoc, kernel.map, kernel.lift_ι,
    kernel.lift_ι_assoc] using projectivePresentationDelta_naturality F S hS S' hS' φ

end Presentation

section ExactTarget

variable {E : Type uE} [Category.{vE} E] [Abelian E]
  (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

@[reassoc]
theorem projectivePresentationDelta_exactTarget :
    (F.leftDerivedCompIsoOfPreservesHomology H 1).hom.app S.X₃ ≫
        projectivePresentationDelta (F ⋙ H) S hS =
      H.map (projectivePresentationDelta F S hS) := by
  have hd := F.leftDerivedCompIsoOfPreservesHomology_hom_LDdelta H 0 S hS
  have hu := NatTrans.congr_app
    (F.leftDerivedCompIsoOfPreservesHomology_hom_fromLeftDerivedZero H) S.X₁
  change (F.leftDerivedCompIsoOfPreservesHomology H 0).hom.app S.X₁ ≫
      (F ⋙ H).fromLeftDerivedZero.app S.X₁ = H.map (F.fromLeftDerivedZero.app S.X₁) at hu
  dsimp only [projectivePresentationDelta]
  calc
    _ = ((F.leftDerivedCompIsoOfPreservesHomology H 1).hom.app S.X₃ ≫
        LDdelta (F ⋙ H) 0 S hS) ≫ (F ⋙ H).fromLeftDerivedZero.app S.X₁ :=
      (Category.assoc _ _ _).symm
    _ = (H.map (LDdelta F 0 S hS) ≫
        (F.leftDerivedCompIsoOfPreservesHomology H 0).hom.app S.X₁) ≫
          (F ⋙ H).fromLeftDerivedZero.app S.X₁ :=
      congrArg (fun t => t ≫ (F ⋙ H).fromLeftDerivedZero.app S.X₁) hd
    _ = H.map (LDdelta F 0 S hS) ≫
        ((F.leftDerivedCompIsoOfPreservesHomology H 0).hom.app S.X₁ ≫
          (F ⋙ H).fromLeftDerivedZero.app S.X₁) := Category.assoc _ _ _
    _ = H.map (LDdelta F 0 S hS) ≫ H.map (F.fromLeftDerivedZero.app S.X₁) :=
      congrArg (fun t => H.map (LDdelta F 0 S hS) ≫ t) hu
    _ = _ := (H.map_comp _ _).symm

/-- Exact targets carry the same connecting-normalized kernel identification. -/
@[reassoc]
theorem projectivePresentationFirstDerivedKernelIso_exactTarget :
    (F.leftDerivedCompIsoOfPreservesHomology H 1).hom.app S.X₃ ≫
        (projectivePresentationFirstDerivedKernelIso (F ⋙ H) S hS).hom =
      H.map (projectivePresentationFirstDerivedKernelIso F S hS).hom ≫
        (PreservesKernel.iso H (F.map S.f)).hom := by
  apply (cancel_mono (kernel.ι ((F ⋙ H).map S.f))).1
  calc
    _ = (F.leftDerivedCompIsoOfPreservesHomology H 1).hom.app S.X₃ ≫
        projectivePresentationDelta (F ⋙ H) S hS :=
      (Category.assoc _ _ _).trans
        (congrArg (fun t => (F.leftDerivedCompIsoOfPreservesHomology H 1).hom.app S.X₃ ≫ t)
          (projectivePresentationFirstDerivedKernelIso_hom_ι (F ⋙ H) S hS))
    _ = H.map (projectivePresentationDelta F S hS) :=
      projectivePresentationDelta_exactTarget F S hS H
    _ = _ := by
      simp only [Functor.comp_map, Category.assoc, PreservesKernel.iso_hom,
        kernelComparison_comp_ι, ← H.map_comp,
        projectivePresentationFirstDerivedKernelIso_hom_ι]

end ExactTarget

end CategoryTheory.LeftDerivedDelta
