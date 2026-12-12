/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.EndpointStabilizationCoefficientChange
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import MathlibExt.Algebra.Homology.SpectralObject.CoefficientChange

/-!
# Exact coefficient transport of restriction-kernel grades

An additive functor preserving finite limits and finite colimits transports
the restriction kernels and the cokernels of their ordered
inclusions. The comparisons preserve the cohomology inclusion
and quotient maps and are natural in morphisms of spectral objects.

The stable-interval and finite-window charts commute with these canonical
comparisons. Finite windows retain their endpoint vanishings in
degrees `n+1` and `n-1`.

Coefficient transformations commute with these comparisons. Identity and
composite coefficient changes satisfy the unit and associator laws.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject

universe uC vC uD vD uI

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {ι : Type uI} [Preorder ι] [OrderBot ι] [OrderTop ι]

/-- Let C,D be abelian categories, F : C → D additive exact, and Y a spectral object over a bounded
preorder. Fix an integer degree n and a cut i. The restriction-kernel piece comparison is the
preserved-kernel isomorphism, with both subobject representative charts retained. -/
def mapSpectralObjectKernelFiltrationIso
    (Y : CategoryTheory.Abelian.SpectralObject C ι) (n : ℤ) (i : ι) :
    F.obj (Y.stableIntervalKernelFiltration n i : C) ≅
      ((F.mapSpectralObject Y).stableIntervalKernelFiltration n i : D) :=
  F.mapIso (kernelSubobjectIso (Y.stableIntervalAbutmentRestriction n i)) ≪≫
    PreservesKernel.iso F (Y.stableIntervalAbutmentRestriction n i) ≪≫
      (kernelSubobjectIso ((F.mapSpectralObject Y).stableIntervalAbutmentRestriction n i)).symm

/-- Let C,D be abelian categories, F : C → D additive exact, and Y a spectral object over a bounded
preorder. Fix an integer degree n and a cut i. The piece comparison preserves the inclusion into
cohomology. -/
@[reassoc]
theorem mapSpectralObjectKernelFiltrationIso_arrow
    (Y : CategoryTheory.Abelian.SpectralObject C ι) (n : ℤ) (i : ι) :
    (F.mapSpectralObjectKernelFiltrationIso Y n i).hom ≫
        ((F.mapSpectralObject Y).stableIntervalKernelFiltration n i).arrow =
      F.map (Y.stableIntervalKernelFiltration n i).arrow := by
  simp only [mapSpectralObjectKernelFiltrationIso, stableIntervalKernelFiltration,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    kernelSubobject_arrow', PreservesKernel.iso_hom, kernelComparison_comp_ι]
  rw [← F.map_comp, kernelSubobject_arrow]

/-- Let C,D be abelian categories, F : C → D additive exact, and Y a spectral object over a bounded
preorder. Fix an integer degree n and ordered cuts i₁ ≤ i₂. Ordered kernel inclusions commute with
their exact coefficient charts. -/
@[reassoc]
theorem mapSpectralObjectKernelFiltrationIso_ordered
    (Y : CategoryTheory.Abelian.SpectralObject C ι) (n : ℤ) {i₁ i₂ : ι} (h : i₁ ≤ i₂) :
    F.map (Subobject.ofLE _ _ (Y.stableIntervalKernelFiltration_monotone n h)) ≫
        (F.mapSpectralObjectKernelFiltrationIso Y n i₂).hom =
      (F.mapSpectralObjectKernelFiltrationIso Y n i₁).hom ≫
        Subobject.ofLE _ _ ((F.mapSpectralObject Y).stableIntervalKernelFiltration_monotone n h) := by
  apply (cancel_mono ((F.mapSpectralObject Y).stableIntervalKernelFiltration n i₂).arrow).1
  simp only [Category.assoc, mapSpectralObjectKernelFiltrationIso_arrow,
    Subobject.ofLE_arrow]
  rw [← F.map_comp, Subobject.ofLE_arrow]

/-- Let C,D be abelian categories, F : C → D additive exact, and Y a spectral object over a bounded
preorder. Fix an integer degree n and ordered cuts i₁ ≤ i₂. The canonical comparison of the
kernel-filtration grade uses preservation of its cokernel and the two proved piece comparisons. -/
def mapSpectralObjectKernelGradedIso
    (Y : CategoryTheory.Abelian.SpectralObject C ι) (n : ℤ) {i₁ i₂ : ι} (h : i₁ ≤ i₂) :
    F.obj (Y.stableIntervalKernelGraded n h) ≅
      (F.mapSpectralObject Y).stableIntervalKernelGraded n h :=
  PreservesCokernel.iso F (Subobject.ofLE _ _ (Y.stableIntervalKernelFiltration_monotone n h)) ≪≫
    cokernel.mapIso _ _ (F.mapSpectralObjectKernelFiltrationIso Y n i₁)
      (F.mapSpectralObjectKernelFiltrationIso Y n i₂)
      (F.mapSpectralObjectKernelFiltrationIso_ordered Y n h)

/-- Let C,D be abelian categories, F : C → D additive exact, and Y a spectral object over a bounded
preorder. Fix an integer degree n and ordered cuts i₁ ≤ i₂. The grade comparison preserves the
cohomology quotient projection. -/
@[reassoc]
theorem mapSpectralObjectKernelGradedIso_π
    (Y : CategoryTheory.Abelian.SpectralObject C ι) (n : ℤ) {i₁ i₂ : ι} (h : i₁ ≤ i₂) :
    F.map (cokernel.π (Subobject.ofLE _ _ (Y.stableIntervalKernelFiltration_monotone n h))) ≫
        (F.mapSpectralObjectKernelGradedIso Y n h).hom =
      (F.mapSpectralObjectKernelFiltrationIso Y n i₂).hom ≫
        cokernel.π (Subobject.ofLE _ _
          ((F.mapSpectralObject Y).stableIntervalKernelFiltration_monotone n h)) := by
  simp only [mapSpectralObjectKernelGradedIso, Iso.trans_hom, cokernel.mapIso_hom]
  rw [← Category.assoc, PreservesCokernel.π_iso_hom, cokernel.map, cokernel.π_desc]

/-- Let F : C → D be additive exact between abelian categories and φ : Y → Z a spectral morphism over a
bounded preorder. Fix an integer degree n and a cut i. Piece transport is natural in the
spectral-object morphism. -/
@[reassoc]
theorem mapSpectralObjectKernelFiltrationIso_naturality
    {Y Z : CategoryTheory.Abelian.SpectralObject C ι} (φ : Y ⟶ Z) (n : ℤ) (i : ι) :
    F.map (φ.stableIntervalKernelMap n i) ≫ (F.mapSpectralObjectKernelFiltrationIso Z n i).hom =
      (F.mapSpectralObjectKernelFiltrationIso Y n i).hom ≫
        (F.mapSpectralObjectHom φ).stableIntervalKernelMap n i := by
  apply (cancel_mono ((F.mapSpectralObject Z).stableIntervalKernelFiltration n i).arrow).1
  simp only [Category.assoc, mapSpectralObjectKernelFiltrationIso_arrow,
    Hom.stableIntervalKernelMap_arrow, mapSpectralObjectHom_hom_app]
  rw [← F.map_comp, Hom.stableIntervalKernelMap_arrow, F.map_comp]
/-- An additive exact functor F : C → D of abelian categories maps the cokernel projection of any
morphism a : U → V to an epimorphism, by preservation of its cokernel. -/

private theorem map_cokernelπ_epi {U V : C} (a : U ⟶ V) : Epi (F.map (cokernel.π a)) := by
  have h : F.map (cokernel.π a) =
      cokernel.π (F.map a) ≫ (PreservesCokernel.iso F a).inv := by
    rw [← PreservesCokernel.π_iso_hom F a, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [h]
  infer_instance

/-- Let F : C → D be additive exact between abelian categories and φ : Y → Z a spectral morphism over a
bounded preorder. Fix an integer degree n and ordered cuts i₁ ≤ i₂. The canonical grade comparison
is natural in the quotient maps induced by an spectral-object morphism. -/
@[reassoc]
theorem mapSpectralObjectKernelGradedIso_naturality
    {Y Z : CategoryTheory.Abelian.SpectralObject C ι} (φ : Y ⟶ Z)
    (n : ℤ) {i₁ i₂ : ι} (h : i₁ ≤ i₂) :
    F.map (φ.stableIntervalKernelGradedMap n h) ≫ (F.mapSpectralObjectKernelGradedIso Z n h).hom =
      (F.mapSpectralObjectKernelGradedIso Y n h).hom ≫
        (F.mapSpectralObjectHom φ).stableIntervalKernelGradedMap n h := by
  let πY := cokernel.π (Subobject.ofLE _ _ (Y.stableIntervalKernelFiltration_monotone n h))
  let πZ := cokernel.π (Subobject.ofLE _ _ (Z.stableIntervalKernelFiltration_monotone n h))
  let πYF := cokernel.π (Subobject.ofLE _ _
    ((F.mapSpectralObject Y).stableIntervalKernelFiltration_monotone n h))
  let πZF := cokernel.π (Subobject.ofLE _ _
    ((F.mapSpectralObject Z).stableIntervalKernelFiltration_monotone n h))
  letI : Epi (F.map πY) := F.map_cokernelπ_epi _
  apply (cancel_epi (F.map πY)).1
  calc
    F.map πY ≫ F.map (φ.stableIntervalKernelGradedMap n h) ≫
        (F.mapSpectralObjectKernelGradedIso Z n h).hom =
      F.map (φ.stableIntervalKernelMap n i₂ ≫ πZ) ≫
        (F.mapSpectralObjectKernelGradedIso Z n h).hom := by
          rw [← Category.assoc, ← F.map_comp, Hom.stableIntervalKernelGradedMap_π]
    _ = F.map (φ.stableIntervalKernelMap n i₂) ≫
        (F.mapSpectralObjectKernelFiltrationIso Z n i₂).hom ≫ πZF := by
          rw [F.map_comp, Category.assoc, mapSpectralObjectKernelGradedIso_π]
    _ = (F.mapSpectralObjectKernelFiltrationIso Y n i₂).hom ≫
        (F.mapSpectralObjectHom φ).stableIntervalKernelMap n i₂ ≫ πZF := by
          rw [← Category.assoc, mapSpectralObjectKernelFiltrationIso_naturality, Category.assoc]
    _ = (F.mapSpectralObjectKernelFiltrationIso Y n i₂).hom ≫ πYF ≫
        (F.mapSpectralObjectHom φ).stableIntervalKernelGradedMap n h := by
          simpa only [Category.assoc] using congrArg
            (fun k => (F.mapSpectralObjectKernelFiltrationIso Y n i₂).hom ≫ k)
            ((F.mapSpectralObjectHom φ).stableIntervalKernelGradedMap_π n h).symm
    _ = F.map πY ≫ (F.mapSpectralObjectKernelGradedIso Y n h).hom ≫
        (F.mapSpectralObjectHom φ).stableIntervalKernelGradedMap n h := by
          simpa only [Category.assoc] using congrArg
            (fun k => k ≫ (F.mapSpectralObjectHom φ).stableIntervalKernelGradedMap n h)
            (F.mapSpectralObjectKernelGradedIso_π Y n h).symm
/-- For a spectral object Y in an abelian category over a bounded preorder, the degree-n map from the
bottom-to-i interval to its restriction kernel is the image epimorphism followed by the
image-to-kernel isomorphism. -/

private abbrev intervalStepToKernel
    (Y : CategoryTheory.Abelian.SpectralObject C ι) (n : ℤ) (i : ι) :
    Y.stableIntervalStep n i ⟶ (Y.stableIntervalKernelFiltration n i : C) :=
  Y.stableIntervalStepToImage n i ≫ (Y.stableIntervalImageKernelIso n i).hom
/-- For Y over a bounded preorder, the degree-n interval-to-kernel map at cut i followed by the kernel
inclusion into full endpoint cohomology is the bottom-to-i interval map into that same cohomology
object. -/

private theorem intervalStepToKernel_arrow
    (Y : CategoryTheory.Abelian.SpectralObject C ι) (n : ℤ) (i : ι) :
    intervalStepToKernel Y n i ≫ (Y.stableIntervalKernelFiltration n i).arrow =
      Y.stableIntervalStepToAbutment n i := by
  rw [intervalStepToKernel, Category.assoc, stableIntervalImageKernelIso_hom_arrow]
  exact image.fac _
/-- For additive exact F : C → D and Y over a bounded preorder, the interval-to-kernel map at integer
degree n and cut i commutes with F and the canonical piece comparison. -/

private theorem map_intervalStepToKernel
    (Y : CategoryTheory.Abelian.SpectralObject C ι) (n : ℤ) (i : ι) :
    F.map (intervalStepToKernel Y n i) ≫ (F.mapSpectralObjectKernelFiltrationIso Y n i).hom =
      intervalStepToKernel (F.mapSpectralObject Y) n i := by
  apply (cancel_mono ((F.mapSpectralObject Y).stableIntervalKernelFiltration n i).arrow).1
  simp only [Category.assoc, mapSpectralObjectKernelFiltrationIso_arrow, intervalStepToKernel_arrow]
  rw [← F.map_comp, intervalStepToKernel_arrow] <;> rfl
/-- For Y in an abelian category over a bounded preorder and cuts i₁ ≤ i₂, the degree-n stable-step
projection followed by its kernel-grade chart equals the interval-to-kernel map at i₂ followed by
the quotient by the i₁-piece. -/

private theorem stableIntervalKernelGradedIso_step
    (Y : CategoryTheory.Abelian.SpectralObject C ι) (n : ℤ) {i₁ i₂ : ι} (h : i₁ ≤ i₂) :
    Y.stableIntervalStepToStable n h ≫ (Y.stableIntervalKernelGradedIso n h).hom =
      intervalStepToKernel Y n i₂ ≫
        cokernel.π (Subobject.ofLE _ _ (Y.stableIntervalKernelFiltration_monotone n h)) := by
  rw [← Y.stableIntervalStepToImage_comp_imageToStable n h]
  simp only [intervalStepToKernel, stableIntervalKernelGradedIso, Iso.trans_hom, Category.assoc,
    stableIntervalImageToStable_comp_iso_hom_assoc, stableIntervalImageKernelGradedIso_π] <;> rfl
/-- For additive exact F : C → D and Y over a bounded preorder, the E-object comparison identifies F of
the degree-n stable-step projection with the stable-step projection of the mapped spectral object at
the same cuts i₁ ≤ i₂. -/

private theorem map_stableIntervalStepToStable
    (Y : CategoryTheory.Abelian.SpectralObject C ι) (n : ℤ) {i₁ i₂ : ι} (h : i₁ ≤ i₂) :
    F.map (Y.stableIntervalStepToStable n h) ≫
        (F.mapSpectralObjectEIso Y (stableIntervalLeft i₁) (stableIntervalMiddle h)
          (stableIntervalRight i₂) (n - 1) n (n + 1) (by omega) (by omega)).hom =
      (F.mapSpectralObject Y).stableIntervalStepToStable n h := by
  let f := stableIntervalLeft i₁
  let g := stableIntervalMiddle h
  let fg := stableIntervalLeftMiddle i₂
  let hfg : f ≫ g = fg := stableIntervalLeft_comp_middle h
  let c := F.mapSpectralObjectCyclesIso Y f g n
  have hc : F.map (Y.toCycles f g fg hfg n) ≫ c.hom =
      (F.mapSpectralObject Y).toCycles f g fg hfg n := by
    apply (cancel_mono ((F.mapSpectralObject Y).iCycles f g n)).1
    simp only [Category.assoc, mapSpectralObjectCyclesIso_hom_iCycles, toCycles_i]
    rw [← F.map_comp, toCycles_i] <;> rfl
  change F.map (Y.toCycles f g fg hfg n ≫
      Y.πE f g (stableIntervalRight i₂) (n - 1) n (n + 1) (by omega) (by omega)) ≫
        (F.mapSpectralObjectEIso Y f g (stableIntervalRight i₂)
          (n - 1) n (n + 1) (by omega) (by omega)).hom =
      (F.mapSpectralObject Y).toCycles f g fg hfg n ≫
        (F.mapSpectralObject Y).πE f g (stableIntervalRight i₂)
          (n - 1) n (n + 1) (by omega) (by omega)
  rw [F.map_comp, Category.assoc, mapSpectralObjectEIso_πE, ← Category.assoc, hc]

/-- Let C,D be abelian categories, F : C → D additive exact, and Y a spectral object over a bounded
preorder. Fix an integer degree n and ordered cuts i₁ ≤ i₂. The stable-interval graded chart
commutes with the canonical transport of the restriction-kernel grade. -/
@[reassoc]
theorem mapSpectralObject_stableIntervalKernelGradedIso
    (Y : CategoryTheory.Abelian.SpectralObject C ι) (n : ℤ) {i₁ i₂ : ι} (h : i₁ ≤ i₂) :
    F.map (Y.stableIntervalKernelGradedIso n h).hom ≫
        (F.mapSpectralObjectKernelGradedIso Y n h).hom =
      (F.mapSpectralObjectEIso Y (stableIntervalLeft i₁) (stableIntervalMiddle h)
        (stableIntervalRight i₂) (n - 1) n (n + 1) (by omega) (by omega)).hom ≫
        ((F.mapSpectralObject Y).stableIntervalKernelGradedIso n h).hom := by
  let a := Y.stableIntervalStepToStable n h
  let e := F.mapSpectralObjectEIso Y (stableIntervalLeft i₁) (stableIntervalMiddle h)
    (stableIntervalRight i₂) (n - 1) n (n + 1) (by omega) (by omega)
  have ha : F.map a = (F.mapSpectralObject Y).stableIntervalStepToStable n h ≫ e.inv := by
    rw [← map_stableIntervalStepToStable F Y n h, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  letI : Epi (F.map a) := by rw [ha]; infer_instance
  apply (cancel_epi (F.map a)).1
  calc
    F.map a ≫ F.map (Y.stableIntervalKernelGradedIso n h).hom ≫
        (F.mapSpectralObjectKernelGradedIso Y n h).hom =
      F.map (intervalStepToKernel Y n i₂ ≫
        cokernel.π (Subobject.ofLE _ _ (Y.stableIntervalKernelFiltration_monotone n h))) ≫
          (F.mapSpectralObjectKernelGradedIso Y n h).hom := by
            rw [← Category.assoc, ← F.map_comp, stableIntervalKernelGradedIso_step]
    _ = F.map (intervalStepToKernel Y n i₂) ≫
        (F.mapSpectralObjectKernelFiltrationIso Y n i₂).hom ≫
        cokernel.π (Subobject.ofLE _ _
          ((F.mapSpectralObject Y).stableIntervalKernelFiltration_monotone n h)) := by
            rw [F.map_comp, Category.assoc, mapSpectralObjectKernelGradedIso_π]
    _ = intervalStepToKernel (F.mapSpectralObject Y) n i₂ ≫
        cokernel.π (Subobject.ofLE _ _
          ((F.mapSpectralObject Y).stableIntervalKernelFiltration_monotone n h)) := by
            simpa only [Category.assoc] using congrArg
              (fun k => k ≫ cokernel.π (Subobject.ofLE _ _
                ((F.mapSpectralObject Y).stableIntervalKernelFiltration_monotone n h)))
              (map_intervalStepToKernel F Y n i₂)
    _ = (F.mapSpectralObject Y).stableIntervalStepToStable n h ≫
        ((F.mapSpectralObject Y).stableIntervalKernelGradedIso n h).hom :=
          (stableIntervalKernelGradedIso_step (F.mapSpectralObject Y) n h).symm
    _ = F.map a ≫ e.hom ≫ ((F.mapSpectralObject Y).stableIntervalKernelGradedIso n h).hom := by
          simpa only [Category.assoc] using congrArg
            (fun k => k ≫ ((F.mapSpectralObject Y).stableIntervalKernelGradedIso n h).hom)
            (map_stableIntervalStepToStable F Y n h).symm

/-- Let C,D be abelian categories, F : C → D additive exact, and Y a spectral object over a bounded
preorder. Fix an integer degree n and ordered cuts i₁ ≤ i₂. The finite-window chart commutes with
canonical kernel-grade transport using the same endpoint vanishings in degrees `n+1` and `n-1`. -/
@[reassoc]
theorem mapSpectralObject_finiteIntervalKernelGradedIso_coherence
    (Y : CategoryTheory.Abelian.SpectralObject C ι) (n : ℤ) {i₀ i₁ i₂ i₃ : ι}
    (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂) (h₂₃ : i₂ ≤ i₃)
    (hleft : IsZero ((Y.H (n + 1)).obj (mk₁ (homOfLE (bot_le : (⊥ : ι) ≤ i₀)))))
    (hright : IsZero ((Y.H (n - 1)).obj (mk₁ (homOfLE (le_top : i₃ ≤ (⊤ : ι)))))) :
    F.map (Y.finiteIntervalKernelGradedIso n h₀₁ h₁₂ h₂₃ hleft hright).hom ≫
        (F.mapSpectralObjectKernelGradedIso Y n h₁₂).hom =
      (F.mapSpectralObjectEIso Y (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃)
        (n - 1) n (n + 1) (by omega) (by omega)).hom ≫
        ((F.mapSpectralObject Y).finiteIntervalKernelGradedIso n h₀₁ h₁₂ h₂₃
          (F.map_isZero hleft) (F.map_isZero hright)).hom := by
  have hY : (Y.finiteIntervalKernelGradedIso n h₀₁ h₁₂ h₂₃ hleft hright).hom =
      (Y.finiteIntervalPaddingIso n h₀₁ h₁₂ h₂₃ hleft hright).hom ≫
        (Y.stableIntervalKernelGradedIso n h₁₂).hom := by
    simp only [finiteIntervalKernelGradedIso, finiteIntervalImageCokernelIso,
      stableIntervalKernelGradedIso, Iso.trans_hom, Category.assoc]
  rw [hY, F.map_comp, Category.assoc, mapSpectralObject_stableIntervalKernelGradedIso]
  exact F.mapSpectralObject_finiteIntervalKernelGradedIso Y n h₀₁ h₁₂ h₂₃ hleft hright

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {ι : Type uI} [Preorder ι] [OrderBot ι] [OrderTop ι]

/-- For additive exact functors F,G : C → D of abelian categories, an arbitrary transformation γ : F → G
and Y over a bounded preorder, γ at the degree-n restriction-kernel piece commutes with the F and G
piece comparisons and the kernel map induced by the coefficient spectral morphism. The cut i is
unchanged and γ need not be invertible. -/
@[reassoc]
theorem mapSpectralObjectKernelFiltrationIso_naturality
    (γ : F ⟶ G) (Y : CategoryTheory.Abelian.SpectralObject C ι) (n : ℤ) (i : ι) :
    γ.app (Y.stableIntervalKernelFiltration n i : C) ≫
        (G.mapSpectralObjectKernelFiltrationIso Y n i).hom =
      (F.mapSpectralObjectKernelFiltrationIso Y n i).hom ≫
        ((γ.coefficientChangeSpectralObject ι).app Y).stableIntervalKernelMap n i := by
  apply (cancel_mono ((G.mapSpectralObject Y).stableIntervalKernelFiltration n i).arrow).1
  simp only [Category.assoc, Functor.mapSpectralObjectKernelFiltrationIso_arrow,
    Functor.mapSpectralObjectKernelFiltrationIso_arrow_assoc,
    Hom.stableIntervalKernelMap_arrow, coefficientChangeSpectralObject_app_hom_app]
  exact (γ.naturality (Y.stableIntervalKernelFiltration n i).arrow).symm

/-- For additive exact F,G : C → D of abelian categories, an arbitrary transformation γ : F → G and Y
over a bounded preorder, γ at the source degree-n grade commutes with the canonical F and G grade
comparisons. The other map is the coefficient spectral morphism on the mapped quotient at the same
cuts i₁ ≤ i₂; γ need not be invertible. -/
@[reassoc]
theorem mapSpectralObjectKernelGradedIso_naturality
    (γ : F ⟶ G) (Y : CategoryTheory.Abelian.SpectralObject C ι)
    (n : ℤ) {i₁ i₂ : ι} (h : i₁ ≤ i₂) :
    γ.app (Y.stableIntervalKernelGraded n h) ≫ (G.mapSpectralObjectKernelGradedIso Y n h).hom =
      (F.mapSpectralObjectKernelGradedIso Y n h).hom ≫
        ((γ.coefficientChangeSpectralObject ι).app Y).stableIntervalKernelGradedMap n h := by
  let πY := cokernel.π (Subobject.ofLE _ _ (Y.stableIntervalKernelFiltration_monotone n h))
  let πF := cokernel.π (Subobject.ofLE _ _
    ((F.mapSpectralObject Y).stableIntervalKernelFiltration_monotone n h))
  let πG := cokernel.π (Subobject.ofLE _ _
    ((G.mapSpectralObject Y).stableIntervalKernelFiltration_monotone n h))
  let φ := (γ.coefficientChangeSpectralObject ι).app Y
  letI : Epi (F.map πY) := F.map_cokernelπ_epi _
  apply (cancel_epi (F.map πY)).1
  calc
    F.map πY ≫ γ.app (Y.stableIntervalKernelGraded n h) ≫
        (G.mapSpectralObjectKernelGradedIso Y n h).hom =
      γ.app (Y.stableIntervalKernelFiltration n i₂ : C) ≫ G.map πY ≫
        (G.mapSpectralObjectKernelGradedIso Y n h).hom := by
          simpa only [Category.assoc] using congrArg
            (fun k => k ≫ (G.mapSpectralObjectKernelGradedIso Y n h).hom) (γ.naturality πY)
    _ = γ.app (Y.stableIntervalKernelFiltration n i₂ : C) ≫
        (G.mapSpectralObjectKernelFiltrationIso Y n i₂).hom ≫ πG := by
          rw [Functor.mapSpectralObjectKernelGradedIso_π]
    _ = (F.mapSpectralObjectKernelFiltrationIso Y n i₂).hom ≫
        φ.stableIntervalKernelMap n i₂ ≫ πG := by
          simpa only [Category.assoc] using congrArg (fun k => k ≫ πG)
            (γ.mapSpectralObjectKernelFiltrationIso_naturality Y n i₂)
    _ = (F.mapSpectralObjectKernelFiltrationIso Y n i₂).hom ≫ πF ≫
        φ.stableIntervalKernelGradedMap n h := by
          simpa only [Category.assoc] using congrArg
            (fun k => (F.mapSpectralObjectKernelFiltrationIso Y n i₂).hom ≫ k)
            (φ.stableIntervalKernelGradedMap_π n h).symm
    _ = F.map πY ≫ (F.mapSpectralObjectKernelGradedIso Y n h).hom ≫
        φ.stableIntervalKernelGradedMap n h := by
          simpa only [Category.assoc] using congrArg
            (fun k => k ≫ φ.stableIntervalKernelGradedMap n h)
            (F.mapSpectralObjectKernelGradedIso_π Y n h).symm

end CategoryTheory.NatTrans

universe uE vE

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {ι : Type uI} [Preorder ι] [OrderBot ι] [OrderTop ι]

/-- For a spectral object Y in an abelian category over a bounded preorder, identity coefficient change
has the identity piece map in every integer degree n after the kernel map of the forward identity
spectral isomorphism, at the same cut i. -/
@[reassoc]
theorem mapSpectralObjectKernelFiltrationIso_id
    (Y : CategoryTheory.Abelian.SpectralObject C ι) (n : ℤ) (i : ι) :
    ((𝟭 C).mapSpectralObjectKernelFiltrationIso Y n i).hom ≫
        ((coefficientChangeSpectralObjectIdIso C ι).app Y).hom.stableIntervalKernelMap n i =
      𝟙 (Y.stableIntervalKernelFiltration n i : C) := by
  let φ := ((coefficientChangeSpectralObjectIdIso C ι).app Y).hom
  have hφ : (φ.hom n).app (mk₁ (stableIntervalFull (ι := ι))) = 𝟙 _ := rfl
  apply (cancel_mono (Y.stableIntervalKernelFiltration n i).arrow).1
  simp only [Category.assoc, Hom.stableIntervalKernelMap_arrow,
    mapSpectralObjectKernelFiltrationIso_arrow,
    mapSpectralObjectKernelFiltrationIso_arrow_assoc, hφ,
    Functor.id_map, Category.comp_id, Category.id_comp]

/-- For Y in an abelian category over a bounded preorder and i₁ ≤ i₂, the identity-functor grade
comparison followed by the grade map of the forward identity spectral isomorphism is the identity on
the source grade in every integer degree n. -/
@[reassoc]
theorem mapSpectralObjectKernelGradedIso_id
    (Y : CategoryTheory.Abelian.SpectralObject C ι) (n : ℤ) {i₁ i₂ : ι} (h : i₁ ≤ i₂) :
    ((𝟭 C).mapSpectralObjectKernelGradedIso Y n h).hom ≫
        ((coefficientChangeSpectralObjectIdIso C ι).app Y).hom.stableIntervalKernelGradedMap n h =
      𝟙 (Y.stableIntervalKernelGraded n h) := by
  let φ := ((coefficientChangeSpectralObjectIdIso C ι).app Y).hom
  let πY := cokernel.π (Subobject.ofLE _ _ (Y.stableIntervalKernelFiltration_monotone n h))
  have hπ : πY ≫ ((𝟭 C).mapSpectralObjectKernelGradedIso Y n h).hom =
      ((𝟭 C).mapSpectralObjectKernelFiltrationIso Y n i₂).hom ≫
        cokernel.π (Subobject.ofLE _ _
          (((𝟭 C).mapSpectralObject Y).stableIntervalKernelFiltration_monotone n h)) := by
    simpa only [Functor.id_map] using (𝟭 C).mapSpectralObjectKernelGradedIso_π Y n h
  apply (cancel_epi πY).1
  calc
    πY ≫ ((𝟭 C).mapSpectralObjectKernelGradedIso Y n h).hom ≫
        φ.stableIntervalKernelGradedMap n h =
      ((𝟭 C).mapSpectralObjectKernelFiltrationIso Y n i₂).hom ≫
        φ.stableIntervalKernelMap n i₂ ≫ πY := by
          rw [← Category.assoc, hπ, Category.assoc, Hom.stableIntervalKernelGradedMap_π]
    _ = πY := by rw [← Category.assoc, mapSpectralObjectKernelFiltrationIso_id, Category.id_comp]
    _ = πY ≫ 𝟙 _ := (Category.comp_id _).symm

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- For additive exact F : C → D and G : D → E of abelian categories and a spectral object Y over a
bounded preorder, direct change by F ⋙ G on the degree-n restriction kernel, then the forward
spectral associator map, equals G of the F piece comparison followed by the G comparison at the same
cut i, for every integer n. -/
@[reassoc]
theorem mapSpectralObjectKernelFiltrationIso_comp
    (Y : CategoryTheory.Abelian.SpectralObject C ι) (n : ℤ) (i : ι) :
    ((F ⋙ G).mapSpectralObjectKernelFiltrationIso Y n i).hom ≫
        ((F.coefficientChangeSpectralObjectCompIso G ι).app Y).hom.stableIntervalKernelMap n i =
      G.map (F.mapSpectralObjectKernelFiltrationIso Y n i).hom ≫
        (G.mapSpectralObjectKernelFiltrationIso (F.mapSpectralObject Y) n i).hom := by
  let φ := ((F.coefficientChangeSpectralObjectCompIso G ι).app Y).hom
  have hφ : (φ.hom n).app (mk₁ (stableIntervalFull (ι := ι))) = 𝟙 _ := rfl
  apply (cancel_mono
    ((G.mapSpectralObject (F.mapSpectralObject Y)).stableIntervalKernelFiltration n i).arrow).1
  simp only [Category.assoc, Hom.stableIntervalKernelMap_arrow,
    mapSpectralObjectKernelFiltrationIso_arrow,
    mapSpectralObjectKernelFiltrationIso_arrow_assoc, hφ, Category.comp_id, Functor.comp_map]
  rw [← G.map_comp, mapSpectralObjectKernelFiltrationIso_arrow]

/-- For additive exact F : C → D and G : D → E of abelian categories and a spectral object Y over a
bounded preorder, the degree-n grade comparison for F ⋙ G followed by the forward spectral
associator grade map equals G of the F comparison followed by the G comparison, for every integer n.
The ordered cuts i₁ ≤ i₂ and their quotient projections are unchanged. -/
@[reassoc]
theorem mapSpectralObjectKernelGradedIso_comp
    (Y : CategoryTheory.Abelian.SpectralObject C ι) (n : ℤ) {i₁ i₂ : ι} (h : i₁ ≤ i₂) :
    ((F ⋙ G).mapSpectralObjectKernelGradedIso Y n h).hom ≫
        ((F.coefficientChangeSpectralObjectCompIso G ι).app Y).hom.stableIntervalKernelGradedMap n h =
      G.map (F.mapSpectralObjectKernelGradedIso Y n h).hom ≫
        (G.mapSpectralObjectKernelGradedIso (F.mapSpectralObject Y) n h).hom := by
  let φ := ((F.coefficientChangeSpectralObjectCompIso G ι).app Y).hom
  let πY := cokernel.π (Subobject.ofLE _ _ (Y.stableIntervalKernelFiltration_monotone n h))
  let πF := cokernel.π (Subobject.ofLE _ _
    ((F.mapSpectralObject Y).stableIntervalKernelFiltration_monotone n h))
  let πFG := cokernel.π (Subobject.ofLE _ _
    ((G.mapSpectralObject (F.mapSpectralObject Y)).stableIntervalKernelFiltration_monotone n h))
  letI : Epi ((F ⋙ G).map πY) := (F ⋙ G).map_cokernelπ_epi _
  apply (cancel_epi ((F ⋙ G).map πY)).1
  calc
    (F ⋙ G).map πY ≫ ((F ⋙ G).mapSpectralObjectKernelGradedIso Y n h).hom ≫
        φ.stableIntervalKernelGradedMap n h =
      ((F ⋙ G).mapSpectralObjectKernelFiltrationIso Y n i₂).hom ≫
        φ.stableIntervalKernelMap n i₂ ≫ πFG := by
          rw [← Category.assoc, mapSpectralObjectKernelGradedIso_π,
            Category.assoc, Hom.stableIntervalKernelGradedMap_π]
    _ = G.map (F.mapSpectralObjectKernelFiltrationIso Y n i₂).hom ≫
        (G.mapSpectralObjectKernelFiltrationIso (F.mapSpectralObject Y) n i₂).hom ≫ πFG := by
          simpa only [Category.assoc] using congrArg (fun k => k ≫ πFG)
            (F.mapSpectralObjectKernelFiltrationIso_comp G Y n i₂)
    _ = G.map ((F.mapSpectralObjectKernelFiltrationIso Y n i₂).hom ≫ πF) ≫
        (G.mapSpectralObjectKernelGradedIso (F.mapSpectralObject Y) n h).hom := by
          rw [G.map_comp, Category.assoc, mapSpectralObjectKernelGradedIso_π]
    _ = G.map (F.map πY ≫ (F.mapSpectralObjectKernelGradedIso Y n h).hom) ≫
        (G.mapSpectralObjectKernelGradedIso (F.mapSpectralObject Y) n h).hom := by
          rw [mapSpectralObjectKernelGradedIso_π]
    _ = (F ⋙ G).map πY ≫ G.map (F.mapSpectralObjectKernelGradedIso Y n h).hom ≫
        (G.mapSpectralObjectKernelGradedIso (F.mapSpectralObject Y) n h).hom := by
          simp only [Functor.comp_map, G.map_comp, Category.assoc]

end CategoryTheory.Functor
