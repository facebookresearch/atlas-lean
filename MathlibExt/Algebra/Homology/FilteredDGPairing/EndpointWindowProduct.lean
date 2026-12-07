/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.FilteredDGPairing.EndpointComparison
public import MathlibExt.Algebra.Homology.FilteredDGPairing.GradedProduct

/-!
# DG products on native endpoint windows

For a monomorphic cochain filtration with zero bottom, the native
endpoint window is the quotient of two images in total cohomology.
The comparison is the composite of the existing spectral image-quotient
isomorphism and the earned bottom-quotient cohomology comparisons.

The filtered DG product therefore gives a product on these native
endpoint windows. Its computation on the actual image-to-window
projections and its naturality in DG coefficient maps are proved below.
No stabilization bound or multiplication on an endpoint window is assumed.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.MonoidalCategory CategoryTheory.Abelian.SpectralObject

namespace HomologicalComplex.DGCochainPairing.Filtered

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The native endpoint cohomology comparison commutes with original coefficient maps. -/
@[reassoc]
theorem endpointCohomologyIso_coefficient {J J' : EInt ⥤ CochainComplex C ℤ}
    (η : J ⟶ J')
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f))
    (hJ' : ∀ {i j : EInt} (f : i ⟶ j), Mono (J'.map f))
    (hbot : IsZero (J.obj ⊥)) (hbot' : IsZero (J'.obj ⊥)) (n : ℤ) :
    ((ofMonicComplexDiagramMap hJ hJ' η).hom n).app (mk₁ (stableIntervalFull (ι := EInt))) ≫
        (endpointCohomologyIso J' hJ' hbot' n).hom =
      (endpointCohomologyIso J hJ hbot n).hom ≫ HomologicalComplex.homologyMap (η.app ⊤) n := by
  change HomologicalComplex.homologyMap (bottomQuotientCoefficientMap η ⊤) n ≫
      HomologicalComplex.homologyMap (bottomQuotientIso J' hbot' ⊤).hom n =
    HomologicalComplex.homologyMap (bottomQuotientIso J hbot ⊤).hom n ≫
      HomologicalComplex.homologyMap (η.app ⊤) n
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  exact congrArg (fun f => HomologicalComplex.homologyMap f n)
    (bottomQuotientIso_coefficient η hbot hbot' ⊤)

/-- Native endpoint images commute with the original coefficient action on cochain images. -/
@[reassoc]
theorem endpointImageIso_coefficient {J J' : EInt ⥤ CochainComplex C ℤ}
    (η : J ⟶ J')
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f))
    (hJ' : ∀ {i j : EInt} (f : i ⟶ j), Mono (J'.map f))
    (hbot : IsZero (J.obj ⊥)) (hbot' : IsZero (J'.obj ⊥)) (n a : ℤ) :
    (ofMonicComplexDiagramMap hJ hJ' η).stableIntervalImageMap n (a : EInt) ≫
        (endpointImageIso J' hJ' hbot' n a).hom =
      (endpointImageIso J hJ hbot n a).hom ≫ cohomologyImageMap η n a := by
  apply (cancel_mono (Abelian.image.ι (cohomologyToTotal J' n a))).1
  rw [Category.assoc, endpointImageIso_inclusion, ← Category.assoc,
    (ofMonicComplexDiagramMap hJ hJ' η).stableIntervalImageMap_ι,
    Category.assoc, endpointCohomologyIso_coefficient,
    ← Category.assoc, ← endpointImageIso_inclusion,
    Category.assoc, cohomologyImageMap_inclusion]

/-- The native endpoint window is the associated quotient of the actual cochain images. -/
def endpointGradedIso (J : EInt ⥤ CochainComplex C ℤ)
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f))
    (hbot : IsZero (J.obj ⊥)) (n a b : ℤ) (hab : a ≤ b) :
    (ofMonicComplexDiagram J hJ).stableIntervalObj n
        (show (a : EInt) ≤ (b : EInt) by simpa using hab) ≅
      cohomologyImageQuotient J n a b hab :=
  (ofMonicComplexDiagram J hJ).stableIntervalImageCokernelIso n
      (show (a : EInt) ≤ (b : EInt) by simpa using hab) ≪≫
    cokernel.mapIso _ (cohomologyImageStep J n a b hab)
      (endpointImageIso J hJ hbot n a) (endpointImageIso J hJ hbot n b)
      (endpointImageIso_ordered J hJ hbot n a b hab)

/-- The comparison computes on the original native image-to-window projection. -/
@[reassoc (attr := simp)]
theorem endpointGradedIso_projection (J : EInt ⥤ CochainComplex C ℤ)
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f))
    (hbot : IsZero (J.obj ⊥)) (n a b : ℤ) (hab : a ≤ b) :
    (ofMonicComplexDiagram J hJ).stableIntervalImageToStable n
        (show (a : EInt) ≤ (b : EInt) by simpa using hab) ≫
        (endpointGradedIso J hJ hbot n a b hab).hom =
      (endpointImageIso J hJ hbot n b).hom ≫ cokernel.π (cohomologyImageStep J n a b hab) := by
  dsimp only [endpointGradedIso, Iso.trans_hom]
  rw [← Category.assoc,
    CategoryTheory.Abelian.SpectralObject.stableIntervalImageToStable_comp_iso_hom,
    cokernel.mapIso_hom, cokernel.map, cokernel.π_desc]

/-- The native endpoint-window comparison is natural in the original filtered cochain map. -/
@[reassoc]
theorem endpointGradedIso_coefficient {J J' : EInt ⥤ CochainComplex C ℤ}
    (η : J ⟶ J')
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f))
    (hJ' : ∀ {i j : EInt} (f : i ⟶ j), Mono (J'.map f))
    (hbot : IsZero (J.obj ⊥)) (hbot' : IsZero (J'.obj ⊥))
    (n a b : ℤ) (hab : a ≤ b) :
    (ofMonicComplexDiagramMap hJ hJ' η).stableIntervalMap n
        (show (a : EInt) ≤ (b : EInt) by simpa using hab) ≫
        (endpointGradedIso J' hJ' hbot' n a b hab).hom =
      (endpointGradedIso J hJ hbot n a b hab).hom ≫ cohomologyImageQuotientMap η n a b hab := by
  let φ := ofMonicComplexDiagramMap hJ hJ' η
  let h := show (a : EInt) ≤ (b : EInt) by simpa using hab
  apply (cancel_epi ((ofMonicComplexDiagram J hJ).stableIntervalImageToStable n h)).1
  calc
    _ = φ.stableIntervalImageMap n (b : EInt) ≫
        (ofMonicComplexDiagram J' hJ').stableIntervalImageToStable n h ≫
        (endpointGradedIso J' hJ' hbot' n a b hab).hom := by
      rw [← Category.assoc, φ.stableIntervalImageToStable_naturality, Category.assoc]
    _ = (endpointImageIso J hJ hbot n b).hom ≫ cohomologyImageMap η n b ≫
        cokernel.π (cohomologyImageStep J' n a b hab) := by
      rw [endpointGradedIso_projection, ← Category.assoc,
        endpointImageIso_coefficient, Category.assoc]
    _ = _ := by
      rw [← cohomologyImageQuotientMap_projection η n a b hab,
        ← Category.assoc, ← endpointGradedIso_projection, Category.assoc]

section Products

variable [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight X)]
  {F G H : EInt ⥤ CochainComplex C ℤ} (D : Filtered F G H)
  [HomologicalComplex.HasTensor (F.obj ⊤) (G.obj ⊤)]
  [∀ a b : ℤ, HomologicalComplex.HasTensor (F.obj (a : EInt)) (G.obj (b : EInt))]

/-- The DG product on the native endpoint windows, constructed through the earned image quotients. -/
def nativeEndpointProduct
    (hF : ∀ {i j : EInt} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : EInt} (f : i ⟶ j), Mono (G.map f))
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (hbotF : IsZero (F.obj ⊥)) (hbotG : IsZero (G.obj ⊥)) (hbotH : IsZero (H.obj ⊥))
    (a b c d s t n m k : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t) (hnm : n + m = k) :
    (ofMonicComplexDiagram F hF).stableIntervalObj n
        (show (a : EInt) ≤ (b : EInt) by simpa using hab) ⊗
      (ofMonicComplexDiagram G hG).stableIntervalObj m
        (show (c : EInt) ≤ (d : EInt) by simpa using hcd) ⟶
      (ofMonicComplexDiagram H hH).stableIntervalObj k
        (show (s : EInt) ≤ (t : EInt) by simpa using hst) :=
  ((endpointGradedIso F hF hbotF n a b hab).hom ⊗ₘ
      (endpointGradedIso G hG hbotG m c d hcd).hom) ≫
    D.cohomologyImageGradedProduct hH a b c d s t n m k
      hab hcd hst hleft hright hupper hnm ≫
    (endpointGradedIso H hH hbotH k s t hst).inv

/-- The literal product square under the constructed native endpoint comparison. -/
@[reassoc]
theorem nativeEndpointProduct_comparison
    (hF : ∀ {i j : EInt} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : EInt} (f : i ⟶ j), Mono (G.map f))
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (hbotF : IsZero (F.obj ⊥)) (hbotG : IsZero (G.obj ⊥)) (hbotH : IsZero (H.obj ⊥))
    (a b c d s t n m k : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t) (hnm : n + m = k) :
    D.nativeEndpointProduct hF hG hH hbotF hbotG hbotH a b c d s t n m k
        hab hcd hst hleft hright hupper hnm ≫ (endpointGradedIso H hH hbotH k s t hst).hom =
      ((endpointGradedIso F hF hbotF n a b hab).hom ⊗ₘ
        (endpointGradedIso G hG hbotG m c d hcd).hom) ≫
        D.cohomologyImageGradedProduct hH a b c d s t n m k
          hab hcd hst hleft hright hupper hnm := by
  simp only [nativeEndpointProduct, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The actual native image-to-window projections compute the DG abutment product. -/
@[reassoc]
theorem nativeEndpointProduct_projection
    (hF : ∀ {i j : EInt} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : EInt} (f : i ⟶ j), Mono (G.map f))
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (hbotF : IsZero (F.obj ⊥)) (hbotG : IsZero (G.obj ⊥)) (hbotH : IsZero (H.obj ⊥))
    (a b c d s t n m k : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t) (hnm : n + m = k) :
    ((ofMonicComplexDiagram F hF).stableIntervalImageToStable n
        (show (a : EInt) ≤ (b : EInt) by simpa using hab) ⊗ₘ
      (ofMonicComplexDiagram G hG).stableIntervalImageToStable m
        (show (c : EInt) ≤ (d : EInt) by simpa using hcd)) ≫
      D.nativeEndpointProduct hF hG hH hbotF hbotG hbotH a b c d s t n m k
        hab hcd hst hleft hright hupper hnm ≫ (endpointGradedIso H hH hbotH k s t hst).hom =
      ((endpointImageIso F hF hbotF n b).hom ⊗ₘ
        (endpointImageIso G hG hbotG m d).hom) ≫
        D.cohomologyImageUpperProduct hH b d t n m k hupper hnm ≫
          cokernel.π (cohomologyImageStep H k s t hst) := by
  rw [nativeEndpointProduct_comparison, tensorHom_comp_tensorHom_assoc,
    endpointGradedIso_projection, endpointGradedIso_projection,
    ← tensorHom_comp_tensorHom_assoc, Category.assoc,
    cohomologyImageGradedProduct_projection]

variable {F' G' H' : EInt ⥤ CochainComplex C ℤ} (D' : Filtered F' G' H')
  [HomologicalComplex.HasTensor (F'.obj ⊤) (G'.obj ⊤)]
  [∀ a b : ℤ, HomologicalComplex.HasTensor (F'.obj (a : EInt)) (G'.obj (b : EInt))]

variable {D D'}

/-- Compatible original DG coefficient maps commute with the actual native endpoint product. -/
@[reassoc]
theorem Compatible.nativeEndpointProduct
    {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'} (hD : D.Compatible D' α β γ)
    (hF : ∀ {i j : EInt} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : EInt} (f : i ⟶ j), Mono (G.map f))
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (hF' : ∀ {i j : EInt} (f : i ⟶ j), Mono (F'.map f))
    (hG' : ∀ {i j : EInt} (f : i ⟶ j), Mono (G'.map f))
    (hH' : ∀ {i j : EInt} (f : i ⟶ j), Mono (H'.map f))
    (hbotF : IsZero (F.obj ⊥)) (hbotG : IsZero (G.obj ⊥)) (hbotH : IsZero (H.obj ⊥))
    (hbotF' : IsZero (F'.obj ⊥)) (hbotG' : IsZero (G'.obj ⊥)) (hbotH' : IsZero (H'.obj ⊥))
    (a b c d s t n m k : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t) (hnm : n + m = k) :
    ((ofMonicComplexDiagramMap hF hF' α).stableIntervalMap n
        (show (a : EInt) ≤ (b : EInt) by simpa using hab) ⊗ₘ
      (ofMonicComplexDiagramMap hG hG' β).stableIntervalMap m
        (show (c : EInt) ≤ (d : EInt) by simpa using hcd)) ≫
      D'.nativeEndpointProduct hF' hG' hH' hbotF' hbotG' hbotH' a b c d s t n m k
        hab hcd hst hleft hright hupper hnm =
      D.nativeEndpointProduct hF hG hH hbotF hbotG hbotH a b c d s t n m k
        hab hcd hst hleft hright hupper hnm ≫
      (ofMonicComplexDiagramMap hH hH' γ).stableIntervalMap k
        (show (s : EInt) ≤ (t : EInt) by simpa using hst) := by
  apply (cancel_mono (endpointGradedIso H' hH' hbotH' k s t hst).hom).1
  calc
    _ = ((ofMonicComplexDiagramMap hF hF' α).stableIntervalMap n
          (show (a : EInt) ≤ (b : EInt) by simpa using hab) ⊗ₘ
        (ofMonicComplexDiagramMap hG hG' β).stableIntervalMap m
          (show (c : EInt) ≤ (d : EInt) by simpa using hcd)) ≫
        ((endpointGradedIso F' hF' hbotF' n a b hab).hom ⊗ₘ
          (endpointGradedIso G' hG' hbotG' m c d hcd).hom) ≫
        D'.cohomologyImageGradedProduct hH' a b c d s t n m k
          hab hcd hst hleft hright hupper hnm := by
      rw [Category.assoc, nativeEndpointProduct_comparison]
    _ = ((endpointGradedIso F hF hbotF n a b hab).hom ⊗ₘ
        (endpointGradedIso G hG hbotG m c d hcd).hom) ≫
        D.cohomologyImageGradedProduct hH a b c d s t n m k
          hab hcd hst hleft hright hupper hnm ≫ cohomologyImageQuotientMap γ k s t hst := by
      rw [tensorHom_comp_tensorHom_assoc,
        endpointGradedIso_coefficient α hF hF' hbotF hbotF',
        endpointGradedIso_coefficient β hG hG' hbotG hbotG',
        ← tensorHom_comp_tensorHom_assoc, Category.assoc,
        hD.cohomologyImageGradedProduct hH hH']
    _ = _ := by
      rw [← Category.assoc, ← nativeEndpointProduct_comparison, Category.assoc,
        ← endpointGradedIso_coefficient γ hH hH' hbotH hbotH', ← Category.assoc]

end Products
end HomologicalComplex.DGCochainPairing.Filtered
