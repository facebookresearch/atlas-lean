/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologySequence.ComparisonKernelFunctorTransport

/-!
# Coefficient naturality of comparison-kernel transport

A natural transformation between additive exact functors acts on the
comparison kernels of their images of a diagram of complexes. This action
commutes with the homology, kernel and cokernel transport isomorphisms.
It preserves identities and composition, and is natural in the original
commuting diagram. The abelian categories and complex shape are arbitrary.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uI

namespace HomologicalComplex.HomologySequence.ComparisonKernel.FunctorTransport

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {I : Type uI} {c : ComplexShape I}
  {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

private theorem homologyIso_inv_coefficient (α : F ⟶ G)
    (K : HomologicalComplex C c) (i : I) :
    α.app (K.homology i) ≫ ((G.mapHomologicalComplexHomologyIso c i).app K).inv =
      ((F.mapHomologicalComplexHomologyIso c i).app K).inv ≫
        HomologicalComplex.homologyMap ((α.mapHomologicalComplex c).app K) i := by
  have h := NatTrans.app_homology α (K.sc i)
  change α.app (K.homology i) =
    ((F.mapHomologicalComplexHomologyIso c i).app K).inv ≫
      HomologicalComplex.homologyMap ((α.mapHomologicalComplex c).app K) i ≫
        ((G.mapHomologicalComplexHomologyIso c i).app K).hom at h
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
    congrArg (fun f => f ≫ ((G.mapHomologicalComplexHomologyIso c i).app K).inv) h

private theorem coefficientHomologySquare (α : F ⟶ G)
    {K L : HomologicalComplex C c} (f : K ⟶ L) (i : I) :
    HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map f) i ≫
        HomologicalComplex.homologyMap ((α.mapHomologicalComplex c).app L) i =
      HomologicalComplex.homologyMap ((α.mapHomologicalComplex c).app K) i ≫
        HomologicalComplex.homologyMap ((G.mapHomologicalComplex c).map f) i := by
  simpa only [HomologicalComplex.homologyMap_comp] using
    congrArg (fun f => HomologicalComplex.homologyMap f i)
      ((α.mapHomologicalComplex c).naturality f)

/-- Coefficient transformations commute with the homology-kernel transport. -/
@[reassoc]
theorem homologyKernelIso_coefficient (α : F ⟶ G)
    {K L : HomologicalComplex C c} (f : K ⟶ L) (i : I) :
    α.app (kernel (HomologicalComplex.homologyMap f i)) ≫
        (homologyKernelIso G f i).hom =
      (homologyKernelIso F f i).hom ≫
        kernel.map (HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map f) i)
          (HomologicalComplex.homologyMap ((G.mapHomologicalComplex c).map f) i)
          (HomologicalComplex.homologyMap ((α.mapHomologicalComplex c).app K) i)
          (HomologicalComplex.homologyMap ((α.mapHomologicalComplex c).app L) i)
          (coefficientHomologySquare α f i) := by
  apply (cancel_mono
    (kernel.ι (HomologicalComplex.homologyMap ((G.mapHomologicalComplex c).map f) i))).1
  simp only [Category.assoc, homologyKernelIso_hom_ι, kernel.lift_ι,
    homologyKernelIso_hom_ι_assoc]
  rw [← Category.assoc, ← α.naturality, Category.assoc,
    homologyIso_inv_coefficient]

/-- Coefficient transformations commute with the homology-cokernel transport. -/
@[reassoc]
theorem homologyCokernelIso_coefficient (α : F ⟶ G)
    {K L : HomologicalComplex C c} (f : K ⟶ L) (i : I) :
    α.app (cokernel (HomologicalComplex.homologyMap f i)) ≫
        (homologyCokernelIso G f i).hom =
      (homologyCokernelIso F f i).hom ≫
        cokernel.map (HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map f) i)
          (HomologicalComplex.homologyMap ((G.mapHomologicalComplex c).map f) i)
          (HomologicalComplex.homologyMap ((α.mapHomologicalComplex c).app K) i)
          (HomologicalComplex.homologyMap ((α.mapHomologicalComplex c).app L) i)
          (coefficientHomologySquare α f i) := by
  letI : Epi (F.map (cokernel.π (HomologicalComplex.homologyMap f i))) :=
    (epi_comp_iff_of_isIso _
      (PreservesCokernel.iso F (HomologicalComplex.homologyMap f i)).hom).1
      (by rw [PreservesCokernel.π_iso_hom]; infer_instance)
  apply (cancel_epi (F.map (cokernel.π (HomologicalComplex.homologyMap f i)))).1
  simp only [Category.assoc, π_homologyCokernelIso_hom, cokernel.π_desc,
    π_homologyCokernelIso_hom_assoc]
  rw [← Category.assoc, α.naturality, Category.assoc,
    π_homologyCokernelIso_hom, ← Category.assoc,
    homologyIso_inv_coefficient, Category.assoc]

variable {S T S' T' : ShortComplex (HomologicalComplex C c)}

/-- Applying the coefficient transformation to both endpoints gives an actual
commuting comparison square. -/
theorem comparisonCoefficientSquare (α : F ⟶ G) (φ : S ⟶ T) :
    (F.mapHomologicalComplex c).mapShortComplex.map φ ≫
        T.mapNatTrans (α.mapHomologicalComplex c) =
      S.mapNatTrans (α.mapHomologicalComplex c) ≫
        (G.mapHomologicalComplex c).mapShortComplex.map φ := by
  apply ShortComplex.hom_ext
  · exact (α.mapHomologicalComplex c).naturality φ.τ₁
  · exact (α.mapHomologicalComplex c).naturality φ.τ₂
  · exact (α.mapHomologicalComplex c).naturality φ.τ₃

/-- The map on the comparison kernel induced by the coefficient transformation. -/
def extraKernelCoefficientMap (α : F ⟶ G) (φ : S ⟶ T) (i : I) :
    extraKernel ((F.mapHomologicalComplex c).mapShortComplex.map φ) i ⟶
      extraKernel ((G.mapHomologicalComplex c).mapShortComplex.map φ) i :=
  extraKernelMap ((F.mapHomologicalComplex c).mapShortComplex.map φ)
    ((G.mapHomologicalComplex c).mapShortComplex.map φ)
    (S.mapNatTrans (α.mapHomologicalComplex c))
    (T.mapNatTrans (α.mapHomologicalComplex c)) (comparisonCoefficientSquare α φ) i

/-- The preceding-homology cokernel map induced by the coefficient transformation
commutes with its transport isomorphism. -/
@[reassoc]
theorem cokernelMap_coefficient (α : F ⟶ G) (S : ShortComplex (HomologicalComplex C c))
    (i : I) :
    α.app (cokernelTerm S i) ≫ (homologyCokernelIso G S.g i).hom =
      (homologyCokernelIso F S.g i).hom ≫
        cokernelMap (S.mapNatTrans (α.mapHomologicalComplex c)) i := by
  simpa only [cokernelMap] using homologyCokernelIso_coefficient α S.g i

/-- The map on comparison kernels preserves their actual preceding-cokernel
inclusions. -/
@[reassoc]
theorem extraKernelCoefficientMap_ι (α : F ⟶ G) (φ : S ⟶ T) (i : I) :
    extraKernelCoefficientMap α φ i ≫
        kernel.ι (cokernelMap ((G.mapHomologicalComplex c).mapShortComplex.map φ) i) =
      kernel.ι (cokernelMap ((F.mapHomologicalComplex c).mapShortComplex.map φ) i) ≫
        cokernelMap (S.mapNatTrans (α.mapHomologicalComplex c)) i :=
  extraKernelMap_ι _ _ _ _ _ _

/-- Exact-functor transport is natural in the coefficient transformation. -/
@[reassoc]
theorem extraKernelIso_coefficient (α : F ⟶ G) (φ : S ⟶ T) (i : I) :
    α.app (extraKernel φ i) ≫ (extraKernelIso G φ i).hom =
      (extraKernelIso F φ i).hom ≫ extraKernelCoefficientMap α φ i := by
  apply (cancel_mono
    (kernel.ι (cokernelMap ((G.mapHomologicalComplex c).mapShortComplex.map φ) i))).1
  simp only [Category.assoc, extraKernelIso_hom_ι, extraKernelCoefficientMap_ι,
    extraKernelIso_hom_ι_assoc]
  rw [← Category.assoc, ← α.naturality, Category.assoc, cokernelMap_coefficient]

/-- Identity coefficient transformations act by the identity. -/
@[simp]
theorem extraKernelCoefficientMap_id (φ : S ⟶ T) (i : I) :
    extraKernelCoefficientMap (𝟙 F) φ i =
      𝟙 (extraKernel ((F.mapHomologicalComplex c).mapShortComplex.map φ) i) := by
  apply (cancel_epi (extraKernelIso F φ i).hom).1
  simp only [← extraKernelIso_coefficient, NatTrans.id_app,
    Category.id_comp, Category.comp_id]

/-- Composing coefficient transformations composes their actual kernel maps. -/
@[reassoc]
theorem extraKernelCoefficientMap_comp (α : F ⟶ G) (β : G ⟶ H)
    (φ : S ⟶ T) (i : I) :
    extraKernelCoefficientMap (α ≫ β) φ i =
      extraKernelCoefficientMap α φ i ≫ extraKernelCoefficientMap β φ i := by
  apply (cancel_epi (extraKernelIso F φ i).hom).1
  simp only [← extraKernelIso_coefficient, ← extraKernelIso_coefficient_assoc,
    NatTrans.comp_app, Category.assoc]

private theorem mappedComparisonSquare (F : C ⥤ D) [F.Additive]
    (φ : S ⟶ T) (φ' : S' ⟶ T') (u : S ⟶ S') (v : T ⟶ T')
    (h : φ ≫ v = u ≫ φ') :
    (F.mapHomologicalComplex c).mapShortComplex.map φ ≫
        (F.mapHomologicalComplex c).mapShortComplex.map v =
      (F.mapHomologicalComplex c).mapShortComplex.map u ≫
        (F.mapHomologicalComplex c).mapShortComplex.map φ' := by
  rw [← Functor.map_comp, h, Functor.map_comp]

/-- Coefficient naturality and naturality in the original diagram form the same
commuting square on comparison kernels. -/
@[reassoc]
theorem extraKernelCoefficientMap_diagram (α : F ⟶ G)
    (φ : S ⟶ T) (φ' : S' ⟶ T') (u : S ⟶ S') (v : T ⟶ T')
    (h : φ ≫ v = u ≫ φ') (i : I) :
    extraKernelMap ((F.mapHomologicalComplex c).mapShortComplex.map φ)
        ((F.mapHomologicalComplex c).mapShortComplex.map φ')
        ((F.mapHomologicalComplex c).mapShortComplex.map u)
        ((F.mapHomologicalComplex c).mapShortComplex.map v)
        (mappedComparisonSquare F φ φ' u v h) i ≫ extraKernelCoefficientMap α φ' i =
      extraKernelCoefficientMap α φ i ≫
        extraKernelMap ((G.mapHomologicalComplex c).mapShortComplex.map φ)
          ((G.mapHomologicalComplex c).mapShortComplex.map φ')
          ((G.mapHomologicalComplex c).mapShortComplex.map u)
          ((G.mapHomologicalComplex c).mapShortComplex.map v)
          (mappedComparisonSquare G φ φ' u v h) i := by
  apply (cancel_epi (extraKernelIso F φ i).hom).1
  rw [← Category.assoc, ← extraKernelIso_naturality]
  rw [Category.assoc, ← extraKernelIso_coefficient]
  rw [← Category.assoc, α.naturality, Category.assoc]
  rw [extraKernelIso_naturality]
  rw [← Category.assoc, extraKernelIso_coefficient, Category.assoc]

end HomologicalComplex.HomologySequence.ComparisonKernel.FunctorTransport
