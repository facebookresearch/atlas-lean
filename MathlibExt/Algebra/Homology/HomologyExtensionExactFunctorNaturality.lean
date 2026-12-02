/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomologyExtensionExactFunctor

/-!
# Natural transformations and the homology extension comparison

Let C and D be abelian categories and F,G : C→D preserve zero morphisms and finite
limits and colimits. A natural transformation τ : F⇒G acts on a short exact sequence
S of c-complexes. For actual arrows k→i→j, the canonical comparisons between
F(coker δₖ,ᵢ→Hᵢ(S₂)→ker δᵢ,ⱼ) and the extension of F(S) commute with this action.

The induced target map is the existing homologyExtensionSequenceMap of the pointwise
complex transformation. The quotient and inclusion equations prove its two outer
comparison squares; the native homology comparison proves the middle square.
Composition uses the actual induced maps of homology extensions.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u₁ u₂ v₁ v₂ w

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D] [Abelian C] [Abelian D]
  {ι : Type w} {c : ComplexShape ι}
  {S : ShortComplex (HomologicalComplex C c)}

private theorem mapped_cokernel_projection_epi (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteColimits F]
    {X Y : C} (f : X ⟶ Y) : Epi (F.map (cokernel.π f)) := by
  let q : CokernelCofork f :=
    CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f)
  have hq : IsColimit q := cokernelIsCokernel f
  change Epi (q.map F).π
  exact epi_of_isColimit_cofork (c := q.map F) (CokernelCofork.mapIsColimit q hq F)

private theorem homology_comparison_inv_transformation (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : F ⟶ G) (K : HomologicalComplex C c) (i : ι) :
    τ.app (K.homology i) ≫ ((HomologicalComplex.mapHomologyFunctorIso i G).app K).inv =
      ((HomologicalComplex.mapHomologyFunctorIso i F).app K).inv ≫
        HomologicalComplex.homologyMap ((τ.mapHomologicalComplex c).app K) i := by
  change τ.app ((K.sc i).homology) ≫ ((K.sc i).mapHomologyIso G).inv =
    ((K.sc i).mapHomologyIso F).inv ≫ ShortComplex.homologyMap ((K.sc i).mapNatTrans τ)
  exact NatTrans.app_homology_comp_mapHomologyIso_inv τ (K.sc i)

/-- For abelian C,D, zero-preserving F,G : C→D preserving finite limits and colimits,
a short exact sequence S of c-complexes, actual arrows k→i→j and τ:F⇒G, the left
comparison square is τ_cokerδ≫E_G,left = E_F,left≫Ψ_τ,left. Here δ is δₖ,ᵢ of S,
and Ψ_τ is the canonical extension map of S.mapNatTrans(τ.mapHomologicalComplex c). -/
theorem homologyExtensionMapFunctorIso_naturality_τ₁ (hS : S.ShortExact) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : F ⟶ G) (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    τ.app (cokernel (hS.δ k i hki)) ≫
        (connectingCokernelMapFunctorIso hS G k i hki).hom =
      (connectingCokernelMapFunctorIso hS F k i hki).hom ≫
        (homologyExtensionSequenceMap (S.mapNatTrans (τ.mapHomologicalComplex c))
          (hS.map_of_exact (F.mapHomologicalComplex c))
          (hS.map_of_exact (G.mapHomologicalComplex c)) k i j hki hij).τ₁ := by
  let SF := S.map (F.mapHomologicalComplex c)
  let SG := S.map (G.mapHomologicalComplex c)
  let hF : SF.ShortExact := hS.map_of_exact (F.mapHomologicalComplex c)
  let hG : SG.ShortExact := hS.map_of_exact (G.mapHomologicalComplex c)
  let φ : SF ⟶ SG := S.mapNatTrans (τ.mapHomologicalComplex c)
  let ψ := homologyExtensionSequenceMap φ hF hG k i j hki hij
  let ψ₁ : cokernel (hF.δ k i hki) ⟶ cokernel (hG.δ k i hki) := ψ.τ₁
  let eF := connectingCokernelMapFunctorIso hS F k i hki
  let eG := connectingCokernelMapFunctorIso hS G k i hki
  let eHF := (HomologicalComplex.mapHomologyFunctorIso i F).app S.X₁
  let eHG := (HomologicalComplex.mapHomologyFunctorIso i G).app S.X₁
  let q := F.map (cokernel.π (hS.δ k i hki))
  have hq : Epi q := mapped_cokernel_projection_epi F (hS.δ k i hki)
  have hπF : q ≫ eF.hom = eHF.inv ≫ cokernel.π (hF.δ k i hki) :=
    connectingCokernelMapFunctorIso_π_hom hS F k i hki
  have hπG : G.map (cokernel.π (hS.δ k i hki)) ≫ eG.hom =
      eHG.inv ≫ cokernel.π (hG.δ k i hki) :=
    connectingCokernelMapFunctorIso_π_hom hS G k i hki
  have hψ : cokernel.π (hF.δ k i hki) ≫ ψ₁ =
      HomologicalComplex.homologyMap φ.τ₁ i ≫ cokernel.π (hG.δ k i hki) :=
    homologyExtensionSequenceMap_π φ hF hG k i j hki hij
  have hτ : τ.app (S.X₁.homology i) ≫ eHG.inv =
      eHF.inv ≫ HomologicalComplex.homologyMap φ.τ₁ i :=
    homology_comparison_inv_transformation F G τ S.X₁ i
  have hn : q ≫ τ.app (cokernel (hS.δ k i hki)) =
      τ.app (S.X₁.homology i) ≫ G.map (cokernel.π (hS.δ k i hki)) :=
    τ.naturality (cokernel.π (hS.δ k i hki))
  change τ.app (cokernel (hS.δ k i hki)) ≫ eG.hom = eF.hom ≫ ψ₁
  apply (@cancel_epi D _ _ _ _ q hq _ _).1
  rw [← Category.assoc, hn, Category.assoc, hπG, ← Category.assoc, hτ,
    Category.assoc, ← hψ]
  exact (Category.assoc eHF.inv (cokernel.π (hF.δ k i hki)) ψ₁).symm.trans
    ((congrArg (fun a => a ≫ ψ₁) hπF.symm).trans (Category.assoc q eF.hom ψ₁))

/-- For abelian C,D, exact zero-preserving F,G : C→D, a short exact sequence S of
c-complexes, actual arrows k→i→j and τ:F⇒G, the right comparison square is
τ_kerδ≫E_G,right = E_F,right≫Ψ_τ,right. The kernel is that of δᵢ,ⱼ, and Ψ_τ is
the canonical homology-extension map of the pointwise complex transformation. -/
theorem homologyExtensionMapFunctorIso_naturality_τ₃ (hS : S.ShortExact) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : F ⟶ G) (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    τ.app (kernel (hS.δ i j hij)) ≫
        (connectingKernelMapFunctorIso hS G i j hij).hom =
      (connectingKernelMapFunctorIso hS F i j hij).hom ≫
        (homologyExtensionSequenceMap (S.mapNatTrans (τ.mapHomologicalComplex c))
          (hS.map_of_exact (F.mapHomologicalComplex c))
          (hS.map_of_exact (G.mapHomologicalComplex c)) k i j hki hij).τ₃ := by
  let SF := S.map (F.mapHomologicalComplex c)
  let SG := S.map (G.mapHomologicalComplex c)
  let hF : SF.ShortExact := hS.map_of_exact (F.mapHomologicalComplex c)
  let hG : SG.ShortExact := hS.map_of_exact (G.mapHomologicalComplex c)
  let φ : SF ⟶ SG := S.mapNatTrans (τ.mapHomologicalComplex c)
  let ψ := homologyExtensionSequenceMap φ hF hG k i j hki hij
  let ψ₃ : kernel (hF.δ i j hij) ⟶ kernel (hG.δ i j hij) := ψ.τ₃
  let eF := connectingKernelMapFunctorIso hS F i j hij
  let eG := connectingKernelMapFunctorIso hS G i j hij
  let eHF := (HomologicalComplex.mapHomologyFunctorIso i F).app S.X₃
  let eHG := (HomologicalComplex.mapHomologyFunctorIso i G).app S.X₃
  let r := kernel.ι (hG.δ i j hij)
  have hr : Mono r :=
    mono_of_isLimit_fork
      (c := KernelFork.ofι r (kernel.condition (hG.δ i j hij)))
      (kernelIsKernel (hG.δ i j hij))
  have hιF : eF.hom ≫ kernel.ι (hF.δ i j hij) =
      F.map (kernel.ι (hS.δ i j hij)) ≫ eHF.inv :=
    connectingKernelMapFunctorIso_hom_ι hS F i j hij
  have hιG : eG.hom ≫ r = G.map (kernel.ι (hS.δ i j hij)) ≫ eHG.inv :=
    connectingKernelMapFunctorIso_hom_ι hS G i j hij
  have hψ : ψ₃ ≫ r =
      kernel.ι (hF.δ i j hij) ≫ HomologicalComplex.homologyMap φ.τ₃ i :=
    homologyExtensionSequenceMap_ι φ hF hG k i j hki hij
  have hτ : τ.app (S.X₃.homology i) ≫ eHG.inv =
      eHF.inv ≫ HomologicalComplex.homologyMap φ.τ₃ i :=
    homology_comparison_inv_transformation F G τ S.X₃ i
  have hn : F.map (kernel.ι (hS.δ i j hij)) ≫ τ.app (S.X₃.homology i) =
      τ.app (kernel (hS.δ i j hij)) ≫ G.map (kernel.ι (hS.δ i j hij)) :=
    τ.naturality (kernel.ι (hS.δ i j hij))
  change τ.app (kernel (hS.δ i j hij)) ≫ eG.hom = eF.hom ≫ ψ₃
  apply (@cancel_mono D _ _ _ _ r hr _ _).1
  rw [Category.assoc, hιG, ← Category.assoc, ← hn, Category.assoc, hτ,
    ← Category.assoc, ← hιF, Category.assoc, ← hψ]
  exact (Category.assoc eF.hom ψ₃ r).symm

/-- Let C,D be abelian, F,G:C→D preserve zero morphisms and finite limits and
colimits, S be a short exact sequence of c-complexes, k→i→j actual shape arrows,
and τ:F⇒G. The comparison of F applied to cokerδₖ,ᵢ→Hᵢ(S₂)→kerδᵢ,ⱼ with the
extension of F(S) is natural in τ: E(S).mapNatTransτ≫E_G = E_F≫Ψ_τ. -/
theorem homologyExtensionMapFunctorIso_naturality_transformation
    (hS : S.ShortExact) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : F ⟶ G) (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    (hS.homologyExtensionSequence k i j hki hij).mapNatTrans τ ≫
        (homologyExtensionMapFunctorIso hS G k i j hki hij).hom =
      (homologyExtensionMapFunctorIso hS F k i j hki hij).hom ≫
        homologyExtensionSequenceMap (S.mapNatTrans (τ.mapHomologicalComplex c))
          (hS.map_of_exact (F.mapHomologicalComplex c))
          (hS.map_of_exact (G.mapHomologicalComplex c)) k i j hki hij := by
  apply ShortComplex.hom_ext
  · simp only [ShortComplex.comp_τ₁, ShortComplex.mapNatTrans_τ₁,
      homologyExtensionMapFunctorIso_hom_τ₁, homologyExtensionSequence_X₁]
    exact homologyExtensionMapFunctorIso_naturality_τ₁ hS F G τ k i j hki hij
  · simp only [ShortComplex.comp_τ₂, ShortComplex.mapNatTrans_τ₂,
      homologyExtensionMapFunctorIso_hom_τ₂, homologyExtensionSequence_X₂,
      homologyExtensionSequenceMap_τ₂]
    exact homology_comparison_inv_transformation F G τ S.X₂ i
  · simp only [ShortComplex.comp_τ₃, ShortComplex.mapNatTrans_τ₃,
      homologyExtensionMapFunctorIso_hom_τ₃, homologyExtensionSequence_X₃]
    exact homologyExtensionMapFunctorIso_naturality_τ₃ hS F G τ k i j hki hij

private theorem pointwise_complex_transformation_comp (F G H : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
    (τ : F ⟶ G) (σ : G ⟶ H) :
    S.mapNatTrans ((τ ≫ σ).mapHomologicalComplex c) =
      S.mapNatTrans (τ.mapHomologicalComplex c) ≫
        S.mapNatTrans (σ.mapHomologicalComplex c) := by
  apply ShortComplex.hom_ext
  · apply HomologicalComplex.hom_ext
    intro n
    rfl
  · apply HomologicalComplex.hom_ext
    intro n
    rfl
  · apply HomologicalComplex.hom_ext
    intro n
    rfl

/-- For abelian C,D, zero-preserving F,G,H:C→D preserving finite limits and
colimits, a short exact sequence S of c-complexes, actual k→i→j and transformations
τ:F⇒G, σ:G⇒H, the comparison for their composite uses the composite of the
actual induced extension maps Ψ_τ≫Ψ_σ. No commutation condition is supplied. -/
theorem homologyExtensionMapFunctorIso_naturality_transformation_comp
    (hS : S.ShortExact) (F G H : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (τ : F ⟶ G) (σ : G ⟶ H) (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    (hS.homologyExtensionSequence k i j hki hij).mapNatTrans (τ ≫ σ) ≫
        (homologyExtensionMapFunctorIso hS H k i j hki hij).hom =
      (homologyExtensionMapFunctorIso hS F k i j hki hij).hom ≫
        (homologyExtensionSequenceMap (S.mapNatTrans (τ.mapHomologicalComplex c))
          (hS.map_of_exact (F.mapHomologicalComplex c))
          (hS.map_of_exact (G.mapHomologicalComplex c)) k i j hki hij ≫
        homologyExtensionSequenceMap (S.mapNatTrans (σ.mapHomologicalComplex c))
          (hS.map_of_exact (G.mapHomologicalComplex c))
          (hS.map_of_exact (H.mapHomologicalComplex c)) k i j hki hij) := by
  rw [homologyExtensionMapFunctorIso_naturality_transformation hS F H (τ ≫ σ),
    pointwise_complex_transformation_comp F G H τ σ,
    homologyExtensionSequenceMap_comp
      (S.mapNatTrans (τ.mapHomologicalComplex c))
      (S.mapNatTrans (σ.mapHomologicalComplex c))
      (hS.map_of_exact (F.mapHomologicalComplex c))
      (hS.map_of_exact (G.mapHomologicalComplex c))
      (hS.map_of_exact (H.mapHomologicalComplex c)) k i j hki hij]

end CategoryTheory.ShortComplex.ShortExact
