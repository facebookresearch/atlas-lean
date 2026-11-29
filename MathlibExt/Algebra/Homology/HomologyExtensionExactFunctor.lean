/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomologyExtensionSequence
public import MathlibExt.Algebra.Homology.ExactFunctorConnecting
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Exact functors and the homology extension

Let C and D be abelian categories, F : C → D preserve zero morphisms and finite
limits and colimits, and S be a short exact sequence of complexes of shape c in C.
For actual shape arrows k → i → j, the canonical comparisons identify F applied
to the extension coker δₖ,ᵢ → Hᵢ(S₂) → ker δᵢ,ⱼ with the corresponding extension
after applying F to S.

The left and right comparisons use preservation of cokernels and kernels,
respectively, followed by the homology comparisons at the two ends of the
connecting map. Their quotient and inclusion equations specify the actual maps.
The middle comparison is the inverse of the canonical homology comparison.
The category and index universes are independent.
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

private theorem inverse_conjugation_square
    {A B A' B' : D} (eA : A' ≅ A) (eB : B' ≅ B)
    (f : A ⟶ B) (g : A' ⟶ B')
    (h : eA.inv ≫ g ≫ eB.hom = f) :
    f ≫ eB.inv = eA.inv ≫ g := by
  calc
    f ≫ eB.inv = (eA.inv ≫ g ≫ eB.hom) ≫ eB.inv :=
      congrArg (fun t : A ⟶ B => t ≫ eB.inv) h.symm
    _ = eA.inv ≫ g := by
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem connecting_mapFunctor_square (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (i j : ι) (hij : c.Rel i j) :
    F.map (hS.δ i j hij) ≫
        ((HomologicalComplex.mapHomologyFunctorIso j F).app S.X₁).inv =
      ((HomologicalComplex.mapHomologyFunctorIso i F).app S.X₃).inv ≫
        (hS.map_of_exact (F.mapHomologicalComplex c)).δ i j hij := by
  have hF : F.Additive := Functor.additive_of_preserves_binary_products F
  have hδ := @delta_mapFunctor C D ι _ _ _ _ c S hS F hF _ _ i j hij
  exact inverse_conjugation_square
    ((HomologicalComplex.mapHomologyFunctorIso i F).app S.X₃)
    ((HomologicalComplex.mapHomologyFunctorIso j F).app S.X₁)
    (F.map (hS.δ i j hij))
    ((hS.map_of_exact (F.mapHomologicalComplex c)).δ i j hij) hδ

private theorem inverse_homology_naturality (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K L : HomologicalComplex C c} (φ : K ⟶ L) (i : ι) :
    F.map (HomologicalComplex.homologyMap φ i) ≫
        ((HomologicalComplex.mapHomologyFunctorIso i F).app L).inv =
      ((HomologicalComplex.mapHomologyFunctorIso i F).app K).inv ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map φ) i :=
  (HomologicalComplex.mapHomologyFunctorIso i F).inv.naturality φ

/-- Let S be a short exact sequence of c-complexes in an abelian category C,
F : C→D preserve zero morphisms and finite limits and colimits, with D abelian,
and i→j be an actual arrow of c. The canonical comparison identifies
F(coker δᵢ,ⱼ) with the cokernel of the connecting map of the F-mapped sequence.
It uses F's cokernel comparison and the inverse homology comparisons at S₃,i
and S₁,j. -/
@[no_expose]
def connectingCokernelMapFunctorIso (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (i j : ι) (hij : c.Rel i j) :
    F.obj (cokernel (hS.δ i j hij)) ≅
      cokernel ((hS.map_of_exact (F.mapHomologicalComplex c)).δ i j hij) :=
  PreservesCokernel.iso F (hS.δ i j hij) ≪≫
    cokernel.mapIso (F.map (hS.δ i j hij))
      ((hS.map_of_exact (F.mapHomologicalComplex c)).δ i j hij)
      ((HomologicalComplex.mapHomologyFunctorIso i F).app S.X₃).symm
      ((HomologicalComplex.mapHomologyFunctorIso j F).app S.X₁).symm
      (connecting_mapFunctor_square hS F i j hij)

/-- For the same abelian categories C,D, exact zero-preserving functor F and
shape arrow i→j, the connecting-cokernel comparison satisfies
F(πδ) ≫ E.hom = e₁,j.inv ≫ πδ', where δ' is the connecting map after applying
F and e₁,j identifies its degree-j homology with F(Hⱼ(S₁)). -/
@[reassoc]
theorem connectingCokernelMapFunctorIso_π_hom (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (i j : ι) (hij : c.Rel i j) :
    F.map (cokernel.π (hS.δ i j hij)) ≫
        (connectingCokernelMapFunctorIso hS F i j hij).hom =
      ((HomologicalComplex.mapHomologyFunctorIso j F).app S.X₁).inv ≫
        cokernel.π ((hS.map_of_exact (F.mapHomologicalComplex c)).δ i j hij) := by
  unfold connectingCokernelMapFunctorIso
  change F.map (cokernel.π (hS.δ i j hij)) ≫
      ((PreservesCokernel.iso F (hS.δ i j hij)).hom ≫
        cokernel.map (F.map (hS.δ i j hij))
          ((hS.map_of_exact (F.mapHomologicalComplex c)).δ i j hij)
          ((HomologicalComplex.mapHomologyFunctorIso i F).app S.X₃).inv
          ((HomologicalComplex.mapHomologyFunctorIso j F).app S.X₁).inv
          (connecting_mapFunctor_square hS F i j hij)) = _
  rw [← Category.assoc, PreservesCokernel.π_iso_hom, cokernel.π_desc]

/-- Let C,D be abelian, F : C→D preserve zero morphisms and finite limits and
colimits, S be a short exact sequence of c-complexes and i→j an actual shape
arrow. The canonical comparison identifies F(ker δᵢ,ⱼ) with the kernel of the
connecting map of the F-mapped sequence. Its two coordinates are the inverse
homology comparisons at S₃,i and S₁,j. -/
@[no_expose]
def connectingKernelMapFunctorIso (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (i j : ι) (hij : c.Rel i j) :
    F.obj (kernel (hS.δ i j hij)) ≅
      kernel ((hS.map_of_exact (F.mapHomologicalComplex c)).δ i j hij) :=
  PreservesKernel.iso F (hS.δ i j hij) ≪≫
    kernel.mapIso (F.map (hS.δ i j hij))
      ((hS.map_of_exact (F.mapHomologicalComplex c)).δ i j hij)
      ((HomologicalComplex.mapHomologyFunctorIso i F).app S.X₃).symm
      ((HomologicalComplex.mapHomologyFunctorIso j F).app S.X₁).symm
      (connecting_mapFunctor_square hS F i j hij)

/-- For abelian C,D and the same F,S,i→j, the connecting-kernel comparison
satisfies E.hom ≫ ιδ' = F(ιδ) ≫ e₃,i.inv. Thus the inclusion of the transported
kernel agrees with F applied to the original inclusion, followed by the
inverse homology comparison at S₃,i. -/
@[reassoc]
theorem connectingKernelMapFunctorIso_hom_ι (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (i j : ι) (hij : c.Rel i j) :
    (connectingKernelMapFunctorIso hS F i j hij).hom ≫
        kernel.ι ((hS.map_of_exact (F.mapHomologicalComplex c)).δ i j hij) =
      F.map (kernel.ι (hS.δ i j hij)) ≫
        ((HomologicalComplex.mapHomologyFunctorIso i F).app S.X₃).inv := by
  unfold connectingKernelMapFunctorIso
  change ((PreservesKernel.iso F (hS.δ i j hij)).hom ≫
      (kernel.map (F.map (hS.δ i j hij))
        ((hS.map_of_exact (F.mapHomologicalComplex c)).δ i j hij)
        ((HomologicalComplex.mapHomologyFunctorIso i F).app S.X₃).inv
        ((HomologicalComplex.mapHomologyFunctorIso j F).app S.X₁).inv
        (connecting_mapFunctor_square hS F i j hij))) ≫
          kernel.ι ((hS.map_of_exact (F.mapHomologicalComplex c)).δ i j hij) = _
  rw [Category.assoc, kernel.lift_ι, ← Category.assoc, PreservesKernel.iso_hom,
    kernelComparison_comp_ι]

private theorem mapped_cokernel_π_epi (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {A B : C} (f : A ⟶ B) : Epi (F.map (cokernel.π f)) := by
  let e := PreservesCokernel.iso F f
  have h : F.map (cokernel.π f) ≫ e.hom = cokernel.π (F.map f) :=
    PreservesCokernel.π_iso_hom F f
  have he : F.map (cokernel.π f) = cokernel.π (F.map f) ≫ e.inv := by
    have ht := congrArg (fun m => m ≫ e.inv) h
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using ht
  rw [he]
  infer_instance

private theorem homologyExtensionMapFunctor_left_square (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    (connectingCokernelMapFunctorIso hS F k i hki).hom ≫
        ((hS.map_of_exact (F.mapHomologicalComplex c)).homologyExtensionSequence
          k i j hki hij).f =
      F.map ((hS.homologyExtensionSequence k i j hki hij).f) ≫
        ((HomologicalComplex.mapHomologyFunctorIso i F).app S.X₂).inv := by
  let T : ShortComplex (HomologicalComplex D c) := S.map (F.mapHomologicalComplex c)
  let hT : T.ShortExact := hS.map_of_exact (F.mapHomologicalComplex c)
  let ES : ShortComplex C := hS.homologyExtensionSequence k i j hki hij
  let ET : ShortComplex D := hT.homologyExtensionSequence k i j hki hij
  let fS : cokernel (hS.δ k i hki) ⟶ S.X₂.homology i := ES.f
  let fT : cokernel (hT.δ k i hki) ⟶ T.X₂.homology i := ET.f
  let e₁ : T.X₁.homology i ≅ F.obj (S.X₁.homology i) :=
    (HomologicalComplex.mapHomologyFunctorIso i F).app S.X₁
  let e₂ : T.X₂.homology i ≅ F.obj (S.X₂.homology i) :=
    (HomologicalComplex.mapHomologyFunctorIso i F).app S.X₂
  let eL : F.obj (cokernel (hS.δ k i hki)) ≅ cokernel (hT.δ k i hki) :=
    connectingCokernelMapFunctorIso hS F k i hki
  let q : F.obj (S.X₁.homology i) ⟶ F.obj (cokernel (hS.δ k i hki)) :=
    F.map (cokernel.π (hS.δ k i hki))
  have hq : Epi q := mapped_cokernel_π_epi F (hS.δ k i hki)
  have hL : q ≫ eL.hom = e₁.inv ≫ cokernel.π (hT.δ k i hki) :=
    connectingCokernelMapFunctorIso_π_hom hS F k i hki
  have hπS : cokernel.π (hS.δ k i hki) ≫ fS =
      HomologicalComplex.homologyMap S.f i :=
    hS.homologyExtensionSequence_π_f k i j hki hij
  have hπT : cokernel.π (hT.δ k i hki) ≫ fT =
      HomologicalComplex.homologyMap T.f i :=
    hT.homologyExtensionSequence_π_f k i j hki hij
  have hπF : q ≫ F.map fS = F.map (HomologicalComplex.homologyMap S.f i) :=
    (F.map_comp _ _).symm.trans (congrArg F.map hπS)
  have hN : F.map (HomologicalComplex.homologyMap S.f i) ≫ e₂.inv =
      e₁.inv ≫ HomologicalComplex.homologyMap T.f i :=
    inverse_homology_naturality F S.f i
  change eL.hom ≫ fT = F.map fS ≫ e₂.inv
  apply (@cancel_epi D _ _ _ _ q hq _ _).1
  calc
    q ≫ (eL.hom ≫ fT) = (q ≫ eL.hom) ≫ fT := (Category.assoc _ _ _).symm
    _ = (e₁.inv ≫ cokernel.π (hT.δ k i hki)) ≫ fT :=
      congrArg (fun f : F.obj (S.X₁.homology i) ⟶ cokernel (hT.δ k i hki) => f ≫ fT) hL
    _ = e₁.inv ≫ (cokernel.π (hT.δ k i hki) ≫ fT) := Category.assoc _ _ _
    _ = e₁.inv ≫ HomologicalComplex.homologyMap T.f i :=
      congrArg (fun f : T.X₁.homology i ⟶ T.X₂.homology i => e₁.inv ≫ f) hπT
    _ = F.map (HomologicalComplex.homologyMap S.f i) ≫ e₂.inv := hN.symm
    _ = (q ≫ F.map fS) ≫ e₂.inv :=
      congrArg (fun f : F.obj (S.X₁.homology i) ⟶ F.obj (S.X₂.homology i) =>
        f ≫ e₂.inv) hπF.symm
    _ = q ≫ (F.map fS ≫ e₂.inv) := Category.assoc _ _ _

private theorem homologyExtensionMapFunctor_right_square (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    ((HomologicalComplex.mapHomologyFunctorIso i F).app S.X₂).inv ≫
        ((hS.map_of_exact (F.mapHomologicalComplex c)).homologyExtensionSequence
          k i j hki hij).g =
      F.map ((hS.homologyExtensionSequence k i j hki hij).g) ≫
        (connectingKernelMapFunctorIso hS F i j hij).hom := by
  let T : ShortComplex (HomologicalComplex D c) := S.map (F.mapHomologicalComplex c)
  let hT : T.ShortExact := hS.map_of_exact (F.mapHomologicalComplex c)
  let ES : ShortComplex C := hS.homologyExtensionSequence k i j hki hij
  let ET : ShortComplex D := hT.homologyExtensionSequence k i j hki hij
  let gS : S.X₂.homology i ⟶ kernel (hS.δ i j hij) := ES.g
  let gT : T.X₂.homology i ⟶ kernel (hT.δ i j hij) := ET.g
  let e₂ : T.X₂.homology i ≅ F.obj (S.X₂.homology i) :=
    (HomologicalComplex.mapHomologyFunctorIso i F).app S.X₂
  let e₃ : T.X₃.homology i ≅ F.obj (S.X₃.homology i) :=
    (HomologicalComplex.mapHomologyFunctorIso i F).app S.X₃
  let eR : F.obj (kernel (hS.δ i j hij)) ≅ kernel (hT.δ i j hij) :=
    connectingKernelMapFunctorIso hS F i j hij
  let r : kernel (hT.δ i j hij) ⟶ T.X₃.homology i := kernel.ι (hT.δ i j hij)
  have hr : Mono r :=
    mono_of_isLimit_fork
      (c := KernelFork.ofι r (kernel.condition (hT.δ i j hij)))
      (kernelIsKernel (hT.δ i j hij))
  have hR : eR.hom ≫ r = F.map (kernel.ι (hS.δ i j hij)) ≫ e₃.inv :=
    connectingKernelMapFunctorIso_hom_ι hS F i j hij
  have hgS : gS ≫ kernel.ι (hS.δ i j hij) = HomologicalComplex.homologyMap S.g i :=
    hS.homologyExtensionSequence_g_ι k i j hki hij
  have hgT : gT ≫ r = HomologicalComplex.homologyMap T.g i :=
    hT.homologyExtensionSequence_g_ι k i j hki hij
  have hgF : F.map gS ≫ F.map (kernel.ι (hS.δ i j hij)) =
      F.map (HomologicalComplex.homologyMap S.g i) :=
    (F.map_comp _ _).symm.trans (congrArg F.map hgS)
  have hN : F.map (HomologicalComplex.homologyMap S.g i) ≫ e₃.inv =
      e₂.inv ≫ HomologicalComplex.homologyMap T.g i :=
    inverse_homology_naturality F S.g i
  change e₂.inv ≫ gT = F.map gS ≫ eR.hom
  apply (@cancel_mono D _ _ _ _ r hr _ _).1
  calc
    (e₂.inv ≫ gT) ≫ r = e₂.inv ≫ (gT ≫ r) := Category.assoc _ _ _
    _ = e₂.inv ≫ HomologicalComplex.homologyMap T.g i :=
      congrArg (fun f : T.X₂.homology i ⟶ T.X₃.homology i => e₂.inv ≫ f) hgT
    _ = F.map (HomologicalComplex.homologyMap S.g i) ≫ e₃.inv := hN.symm
    _ = (F.map gS ≫ F.map (kernel.ι (hS.δ i j hij))) ≫ e₃.inv :=
      congrArg (fun f : F.obj (S.X₂.homology i) ⟶ F.obj (S.X₃.homology i) =>
        f ≫ e₃.inv) hgF.symm
    _ = F.map gS ≫ (F.map (kernel.ι (hS.δ i j hij)) ≫ e₃.inv) :=
      Category.assoc _ _ _
    _ = F.map gS ≫ (eR.hom ≫ r) :=
      congrArg (fun f : F.obj (kernel (hS.δ i j hij)) ⟶ T.X₃.homology i =>
        F.map gS ≫ f) hR.symm
    _ = (F.map gS ≫ eR.hom) ≫ r := (Category.assoc _ _ _).symm

/-- Let S be a short exact sequence of c-complexes in abelian C and F : C→D
preserve zero morphisms and finite limits and colimits, with D abelian. For
actual arrows k→i→j, this is the canonical isomorphism from F applied to
coker δₖ,ᵢ→Hᵢ(S₂)→ker δᵢ,ⱼ to the homology extension of the F-mapped sequence.
Its left and right components are the connecting cokernel and kernel
comparisons; its middle component is the inverse homology comparison. -/
@[no_expose]
def homologyExtensionMapFunctorIso (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    (hS.homologyExtensionSequence k i j hki hij).map F ≅
      (hS.map_of_exact (F.mapHomologicalComplex c)).homologyExtensionSequence
        k i j hki hij :=
  ShortComplex.isoMk
    (connectingCokernelMapFunctorIso hS F k i hki)
    ((HomologicalComplex.mapHomologyFunctorIso i F).app S.X₂).symm
    (connectingKernelMapFunctorIso hS F i j hij)
    (homologyExtensionMapFunctor_left_square hS F k i j hki hij)
    (homologyExtensionMapFunctor_right_square hS F k i j hki hij)

/-- The left component of the exact-functor extension comparison is the
canonical cokernel comparison for δₖ,ᵢ, for the same C,D,F,S,k→i→j. -/
@[simp]
theorem homologyExtensionMapFunctorIso_hom_τ₁ (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    (homologyExtensionMapFunctorIso hS F k i j hki hij).hom.τ₁ =
      (connectingCokernelMapFunctorIso hS F k i hki).hom := by
  unfold homologyExtensionMapFunctorIso
  rfl

/-- The middle component of the extension comparison is the inverse native
homology comparison Hᵢ(F(S₂))≅F(Hᵢ(S₂)), with C,D abelian, F exact and
zero-preserving, and k→i→j the actual shape arrows. -/
@[simp]
theorem homologyExtensionMapFunctorIso_hom_τ₂ (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    (homologyExtensionMapFunctorIso hS F k i j hki hij).hom.τ₂ =
      ((HomologicalComplex.mapHomologyFunctorIso i F).app S.X₂).inv := by
  unfold homologyExtensionMapFunctorIso
  rfl

/-- The right component of the exact-functor extension comparison is the
canonical kernel comparison for δᵢ,ⱼ, for the same C,D,F,S,k→i→j. -/
@[simp]
theorem homologyExtensionMapFunctorIso_hom_τ₃ (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    (homologyExtensionMapFunctorIso hS F k i j hki hij).hom.τ₃ =
      (connectingKernelMapFunctorIso hS F i j hij).hom := by
  unfold homologyExtensionMapFunctorIso
  rfl

/-- The inverse middle component is the native forward homology comparison
Hᵢ(F(S₂))→F(Hᵢ(S₂)), with the original abelian categories, exact functor and
shape arrows k→i→j. -/
@[simp]
theorem homologyExtensionMapFunctorIso_inv_τ₂ (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    (homologyExtensionMapFunctorIso hS F k i j hki hij).inv.τ₂ =
      ((HomologicalComplex.mapHomologyFunctorIso i F).app S.X₂).hom := by
  unfold homologyExtensionMapFunctorIso
  rfl

end CategoryTheory.ShortComplex.ShortExact
