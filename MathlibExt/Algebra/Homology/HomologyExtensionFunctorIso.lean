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
# The natural exact-functor comparison of homology extensions

For an exact zero-preserving F:C→D between abelian categories and actual shape
arrows k→i→j, the objectwise homology-extension comparison is natural in maps
of short exact sequences. It therefore gives a natural isomorphism between
applying F after the extension functor and forming extensions after mapping
complexes by F. Arbitrary diagram families use this same natural isomorphism
through native whiskering. The category and index universes are independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u₁ u₂ v₁ v₂ w

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D] [Abelian C] [Abelian D]
  {ι : Type w} {c : ComplexShape ι}
  {S T : ShortComplex (HomologicalComplex C c)}

private theorem mapped_projection_epi (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteColimits F]
    {X Y : C} (f : X ⟶ Y) : Epi (F.map (cokernel.π f)) := by
  let q : CokernelCofork f :=
    CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f)
  have hq : IsColimit q := cokernelIsCokernel f
  change Epi (q.map F).π
  exact epi_of_isColimit_cofork (c := q.map F) (CokernelCofork.mapIsColimit hq F)

private theorem left_source_naturality (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    F.map (homologyExtensionSequenceMap φ hS hT k i j hki hij).τ₁ ≫
        (connectingCokernelMapFunctorIso hT F k i hki).hom =
      (connectingCokernelMapFunctorIso hS F k i hki).hom ≫
        (homologyExtensionSequenceMap
          ((F.mapHomologicalComplex c).mapShortComplex.map φ)
          (hS.map_of_exact (F.mapHomologicalComplex c))
          (hT.map_of_exact (F.mapHomologicalComplex c)) k i j hki hij).τ₁ := by
  let SF := S.map (F.mapHomologicalComplex c)
  let TF := T.map (F.mapHomologicalComplex c)
  let hSF : SF.ShortExact := hS.map_of_exact (F.mapHomologicalComplex c)
  let hTF : TF.ShortExact := hT.map_of_exact (F.mapHomologicalComplex c)
  let φF := (F.mapHomologicalComplex c).mapShortComplex.map φ
  let ψ := homologyExtensionSequenceMap φ hS hT k i j hki hij
  let ψF := homologyExtensionSequenceMap φF hSF hTF k i j hki hij
  let eS := connectingCokernelMapFunctorIso hS F k i hki
  let eT := connectingCokernelMapFunctorIso hT F k i hki
  let hS₁ := (HomologicalComplex.mapHomologyFunctorIso i F).app S.X₁
  let hT₁ := (HomologicalComplex.mapHomologyFunctorIso i F).app T.X₁
  let q := F.map (cokernel.π (hS.δ k i hki))
  have hq : Epi q := mapped_projection_epi F (hS.δ k i hki)
  have hπ : cokernel.π (hS.δ k i hki) ≫ ψ.τ₁ =
      HomologicalComplex.homologyMap φ.τ₁ i ≫ cokernel.π (hT.δ k i hki) :=
    homologyExtensionSequenceMap_π φ hS hT k i j hki hij
  have hπF : cokernel.π (hSF.δ k i hki) ≫ ψF.τ₁ =
      HomologicalComplex.homologyMap φF.τ₁ i ≫ cokernel.π (hTF.δ k i hki) :=
    homologyExtensionSequenceMap_π φF hSF hTF k i j hki hij
  have hSπ : q ≫ eS.hom = hS₁.inv ≫ cokernel.π (hSF.δ k i hki) :=
    connectingCokernelMapFunctorIso_π_hom hS F k i hki
  have hTπ : F.map (cokernel.π (hT.δ k i hki)) ≫ eT.hom =
      hT₁.inv ≫ cokernel.π (hTF.δ k i hki) :=
    connectingCokernelMapFunctorIso_π_hom hT F k i hki
  have hn : F.map (HomologicalComplex.homologyMap φ.τ₁ i) ≫ hT₁.inv =
      hS₁.inv ≫ HomologicalComplex.homologyMap φF.τ₁ i :=
    (HomologicalComplex.mapHomologyFunctorIso i F).inv.naturality φ.τ₁
  change F.map ψ.τ₁ ≫ eT.hom = eS.hom ≫ ψF.τ₁
  apply (@cancel_epi D _ _ _ _ q hq _ _).1
  rw [← Category.assoc, ← F.map_comp, hπ, F.map_comp, Category.assoc,
    hTπ, ← Category.assoc, hn, Category.assoc, ← hπF,
    ← Category.assoc, ← hSπ, Category.assoc]

private theorem right_source_naturality (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    F.map (homologyExtensionSequenceMap φ hS hT k i j hki hij).τ₃ ≫
        (connectingKernelMapFunctorIso hT F i j hij).hom =
      (connectingKernelMapFunctorIso hS F i j hij).hom ≫
        (homologyExtensionSequenceMap
          ((F.mapHomologicalComplex c).mapShortComplex.map φ)
          (hS.map_of_exact (F.mapHomologicalComplex c))
          (hT.map_of_exact (F.mapHomologicalComplex c)) k i j hki hij).τ₃ := by
  let SF := S.map (F.mapHomologicalComplex c)
  let TF := T.map (F.mapHomologicalComplex c)
  let hSF : SF.ShortExact := hS.map_of_exact (F.mapHomologicalComplex c)
  let hTF : TF.ShortExact := hT.map_of_exact (F.mapHomologicalComplex c)
  let φF := (F.mapHomologicalComplex c).mapShortComplex.map φ
  let ψ := homologyExtensionSequenceMap φ hS hT k i j hki hij
  let ψF := homologyExtensionSequenceMap φF hSF hTF k i j hki hij
  let eS := connectingKernelMapFunctorIso hS F i j hij
  let eT := connectingKernelMapFunctorIso hT F i j hij
  let hS₃ := (HomologicalComplex.mapHomologyFunctorIso i F).app S.X₃
  let hT₃ := (HomologicalComplex.mapHomologyFunctorIso i F).app T.X₃
  let r := kernel.ι (hTF.δ i j hij)
  have hr : Mono r :=
    mono_of_isLimit_fork
      (c := KernelFork.ofι r (kernel.condition (hTF.δ i j hij)))
      (kernelIsKernel (hTF.δ i j hij))
  have hι : ψ.τ₃ ≫ kernel.ι (hT.δ i j hij) =
      kernel.ι (hS.δ i j hij) ≫ HomologicalComplex.homologyMap φ.τ₃ i :=
    homologyExtensionSequenceMap_ι φ hS hT k i j hki hij
  have hιF : ψF.τ₃ ≫ r =
      kernel.ι (hSF.δ i j hij) ≫ HomologicalComplex.homologyMap φF.τ₃ i :=
    homologyExtensionSequenceMap_ι φF hSF hTF k i j hki hij
  have hSι : eS.hom ≫ kernel.ι (hSF.δ i j hij) =
      F.map (kernel.ι (hS.δ i j hij)) ≫ hS₃.inv :=
    connectingKernelMapFunctorIso_hom_ι hS F i j hij
  have hTι : eT.hom ≫ r = F.map (kernel.ι (hT.δ i j hij)) ≫ hT₃.inv :=
    connectingKernelMapFunctorIso_hom_ι hT F i j hij
  have hn : F.map (HomologicalComplex.homologyMap φ.τ₃ i) ≫ hT₃.inv =
      hS₃.inv ≫ HomologicalComplex.homologyMap φF.τ₃ i :=
    (HomologicalComplex.mapHomologyFunctorIso i F).inv.naturality φ.τ₃
  change F.map ψ.τ₃ ≫ eT.hom = eS.hom ≫ ψF.τ₃
  apply (@cancel_mono D _ _ _ _ r hr _ _).1
  rw [Category.assoc, hTι, ← Category.assoc, ← F.map_comp, hι, F.map_comp,
    Category.assoc, hn, ← Category.assoc, ← hSι, Category.assoc,
    ← hιF, ← Category.assoc]

/-- Let C,D be abelian, F:C→D preserve zero morphisms and finite limits and
colimits, φ:S→T be a map of short exact sequences of c-complexes, and k→i→j
actual shape arrows. The extension comparison commutes with the induced
source map: F(Ψ_φ)≫E_T = E_S≫Ψ_(Fφ). All maps are the canonical extension maps. -/
theorem homologyExtensionMapFunctorIso_naturality (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    F.mapShortComplex.map (homologyExtensionSequenceMap φ hS hT k i j hki hij) ≫
        (homologyExtensionMapFunctorIso hT F k i j hki hij).hom =
      (homologyExtensionMapFunctorIso hS F k i j hki hij).hom ≫
        homologyExtensionSequenceMap ((F.mapHomologicalComplex c).mapShortComplex.map φ)
          (hS.map_of_exact (F.mapHomologicalComplex c))
          (hT.map_of_exact (F.mapHomologicalComplex c)) k i j hki hij := by
  apply ShortComplex.hom_ext
  · simp only [ShortComplex.comp_τ₁, Functor.mapShortComplex_map_τ₁,
      homologyExtensionMapFunctorIso_hom_τ₁]
    exact left_source_naturality φ hS hT F k i j hki hij
  · simp only [ShortComplex.comp_τ₂, Functor.mapShortComplex_map_τ₂,
      homologyExtensionMapFunctorIso_hom_τ₂, homologyExtensionSequenceMap_τ₂]
    exact (HomologicalComplex.mapHomologyFunctorIso i F).inv.naturality φ.τ₂
  · simp only [ShortComplex.comp_τ₃, Functor.mapShortComplex_map_τ₃,
      homologyExtensionMapFunctorIso_hom_τ₃]
    exact right_source_naturality φ hS hT F k i j hki hij

/-- For abelian C,D, exact zero-preserving F:C→D and actual shape arrows k→i→j,
forming the canonical homology extension and then applying F is naturally
isomorphic to applying F to complexes and then forming their homology extension.
Both functors take values in the category of short exact sequences in D. -/
def homologyExtensionFunctorIso (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    homologyExtensionFunctor (C := C) k i j hki hij ⋙
        ShortComplex.mapFunctor F (fun Q hQ => hQ.map_of_exact F) ≅
      ShortComplex.mapFunctor (F.mapHomologicalComplex c)
          (fun Q hQ => hQ.map_of_exact (F.mapHomologicalComplex c)) ⋙
        homologyExtensionFunctor (C := D) k i j hki hij :=
  NatIso.ofComponents
    (fun Q => ObjectProperty.FullSubcategory.isoMk
      (homologyExtensionMapFunctorIso Q.property F k i j hki hij))
    (by
      intro Q R φ
      apply ObjectProperty.FullSubcategory.hom_ext
      exact homologyExtensionMapFunctorIso_naturality φ.hom
        Q.property R.property F k i j hki hij)

/-- With the same C,D,F and actual k→i→j, the underlying short-complex map of
the natural comparison at a short exact sequence Q is its canonical
cokernel–homology–kernel comparison, with no added choice of maps. -/
@[simp]
theorem homologyExtensionFunctorIso_app_hom (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j)
    (Q : ShortComplex.ShortExactSequences (HomologicalComplex C c)) :
    ((homologyExtensionFunctorIso F k i j hki hij).app Q).hom.hom =
      (homologyExtensionMapFunctorIso Q.property F k i j hki hij).hom := by
  unfold homologyExtensionFunctorIso
  rfl

end CategoryTheory.ShortComplex.ShortExact
