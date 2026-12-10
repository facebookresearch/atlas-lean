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

public import MathlibExt.Algebra.Homology.ResolutionProductTailSpectralObject
public import MathlibExt.Algebra.Homology.SpectralObject.StableIntervalGraded
public import Mathlib.CategoryTheory.Subobject.Basic
public import MathlibExt.Algebra.Homology.SpectralSequence.InitialPageTower
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp

/-!
# The actual product-tail homology filtration

The filtration pieces are the actual images of tail cohomology in cohomology
of the original chosen product total. Nested-tail factorization gives their
decreasing inclusion maps. Its graded objects are the cokernels of those
actual inclusion maps; no infinity-page comparison is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Abelian.SpectralObject

open ComposableArrows

universe uC uI vC vI

section LeftRestriction

variable {C : Type uC} {I : Type uI} [Category.{vC} C] [Category.{vI} I] [Abelian C]
  (X : SpectralObject C I) {i₀ i₁ i₂ i₃ i₄ : I}
  (u : i₀ ⟶ i₁) (f : i₁ ⟶ i₂) (g : i₂ ⟶ i₃) (h : i₃ ⟶ i₄)
  (n₀ n₁ n₂ : ℤ) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂)

/-- Extending the left interval gives the actual preimage of the new
page subobject under the old cycle projection. The right interval and
its boundary map are retained throughout this square. -/
def cyclesLeftRestrictionPullbackIso :
    X.cycles (u ≫ f) g n₁ ≅
      pullback (X.πE f g h n₀ n₁ n₂ hn₁ hn₂)
        (X.map (u ≫ f) g h f g h
          (fourδ₁Toδ₀ u f g h (u ≫ f) rfl) n₀ n₁ n₂ hn₁ hn₂) := by
  let α := fourδ₁Toδ₀ u f g h (u ≫ f) rfl
  let β := threeδ₁Toδ₀ u f g (u ≫ f) rfl
  let c := X.cyclesMap (u ≫ f) g f g β n₁
  let e := X.map (u ≫ f) g h f g h α n₀ n₁ n₂ hn₁ hn₂
  let π := X.πE f g h n₀ n₁ n₂ hn₁ hn₂
  let π' := X.πE (u ≫ f) g h n₀ n₁ n₂ hn₁ hn₂
  have hc : c ≫ X.iCycles f g n₁ = X.iCycles (u ≫ f) g n₁ := by
    simpa only [Functor.map_id, Category.comp_id] using
      X.cyclesMap_i (u ≫ f) g f g β (𝟙 _) n₁ (by cat_disch)
  have he : e ≫ X.ιE f g h n₀ n₁ n₂ hn₁ hn₂ =
      X.ιE (u ≫ f) g h n₀ n₁ n₂ hn₁ hn₂ := by
    simpa only [opcyclesMap_id, Category.comp_id] using
      X.map_ιE (u ≫ f) g h f g h α (𝟙 _) n₀ n₁ n₂
        (by cat_disch) hn₁ hn₂
  letI : Mono e := mono_of_mono_fac he
  have hw : c ≫ π = π' ≫ e :=
    (X.πE_map (u ≫ f) g h f g h α β n₀ n₁ n₂
      (by cat_disch) hn₁ hn₂).symm
  have hz : (pullback.fst π e ≫ X.iCycles f g n₁) ≫
      X.δ (u ≫ f) g n₁ n₂ hn₂ = 0 := by
    calc
      (pullback.fst π e ≫ X.iCycles f g n₁) ≫ X.δ (u ≫ f) g n₁ n₂ hn₂ =
          pullback.fst π e ≫ (X.iCycles f g n₁ ≫ X.pOpcycles g h n₁) ≫
            X.δFromOpcycles (u ≫ f) g h n₁ n₂ hn₂ := by
              simp only [Category.assoc, pOpcycles_δFromOpcycles]
      _ = pullback.fst π e ≫ (π ≫ X.ιE f g h n₀ n₁ n₂ hn₁ hn₂) ≫
            X.δFromOpcycles (u ≫ f) g h n₁ n₂ hn₂ := by
              simp only [π, πE_ιE]
      _ = pullback.snd π e ≫ (e ≫ X.ιE f g h n₀ n₁ n₂ hn₁ hn₂) ≫
            X.δFromOpcycles (u ≫ f) g h n₁ n₂ hn₂ := by
              simpa only [Category.assoc] using congrArg
                (fun a => a ≫ X.ιE f g h n₀ n₁ n₂ hn₁ hn₂ ≫
                  X.δFromOpcycles (u ≫ f) g h n₁ n₂ hn₂)
                (pullback.condition π e)
      _ = pullback.snd π e ≫ X.ιE (u ≫ f) g h n₀ n₁ n₂ hn₁ hn₂ ≫
            X.δFromOpcycles (u ≫ f) g h n₁ n₂ hn₂ := by
              rw [he, Category.assoc]
      _ = 0 := by simp only [ιE_δFromOpcycles, comp_zero]
  let z := X.liftCycles (u ≫ f) g n₁ n₂ hn₂
    (pullback.fst π e ≫ X.iCycles f g n₁) hz
  have hz_i : z ≫ X.iCycles (u ≫ f) g n₁ =
      pullback.fst π e ≫ X.iCycles f g n₁ := X.liftCycles_i ..
  have hz_c : z ≫ c = pullback.fst π e := by
    apply (cancel_mono (X.iCycles f g n₁)).1
    rw [Category.assoc, hc, hz_i]
  have hz_π : z ≫ π' = pullback.snd π e := by
    apply (cancel_mono e).1
    rw [Category.assoc, ← hw, ← Category.assoc, hz_c, pullback.condition]
  refine
    { hom := pullback.lift c π' hw
      inv := z
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (cancel_mono (X.iCycles (u ≫ f) g n₁)).1
    rw [Category.assoc, hz_i, ← Category.assoc, pullback.lift_fst, hc,
      Category.id_comp]
  · apply pullback.hom_ext
    · simpa only [Category.assoc, pullback.lift_fst, Category.id_comp] using hz_c
    · simpa only [Category.assoc, pullback.lift_snd, Category.id_comp] using hz_π

/-- The finite-cycle pullback comparison retains the old cycle inclusion. -/
@[reassoc]
theorem cyclesLeftRestrictionPullbackIso_fst :
    (X.cyclesLeftRestrictionPullbackIso u f g h n₀ n₁ n₂ hn₁ hn₂).hom ≫
        pullback.fst _ _ =
      X.cyclesMap (u ≫ f) g f g (threeδ₁Toδ₀ u f g (u ≫ f) rfl) n₁ := by
  simp only [cyclesLeftRestrictionPullbackIso, pullback.lift_fst]

/-- The finite-cycle pullback comparison retains the actual new page
projection before any further enlargement of the right interval. -/
@[reassoc]
theorem cyclesLeftRestrictionPullbackIso_snd :
    (X.cyclesLeftRestrictionPullbackIso u f g h n₀ n₁ n₂ hn₁ hn₂).hom ≫
        pullback.snd _ _ = X.πE (u ≫ f) g h n₀ n₁ n₂ hn₁ hn₂ := by
  simp only [cyclesLeftRestrictionPullbackIso, pullback.lift_snd]

end LeftRestriction

end CategoryTheory.Abelian.SpectralObject

namespace HomologicalComplex₂

variable {D : Type u} [Category.{v} D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [K.HasTotal (ComplexShape.down ℤ)]

/-- The actual homology image of the original tail inclusion. -/
def dualResolutionTailHomologyImage (p n : ℤ) :
    Subobject (K.dualResolutionTotal.homology n) :=
  Subobject.mk (image.ι (HomologicalComplex.homologyMap (K.dualResolutionTailInclusion p) n))

/-- The original nested-tail factorization makes the actual images decrease. -/
theorem dualResolutionTailHomologyImage_antitone (n : ℤ) :
    Antitone (fun p => K.dualResolutionTailHomologyImage p n) := by
  intro a b hab
  let f := HomologicalComplex.homologyMap (K.dualResolutionTailInclusion a) n
  let g := HomologicalComplex.homologyMap (K.dualResolutionTailInclusion b) n
  let t := HomologicalComplex.homologyMap (K.dualResolutionTailMap a b hab) n
  have h : t ≫ f = g := by
    rw [← HomologicalComplex.homologyMap_comp, dualResolutionTailMap_inclusion]
  change Subobject.mk (image.ι g) ≤ Subobject.mk (image.ι f)
  let e : image (t ≫ f) ≅ image g := image.eqToIso h
  apply Subobject.mk_le_mk_of_comm (e.inv ≫ image.preComp t f)
  rw [Category.assoc, image.preComp_ι]
  have he : image.ι (t ≫ f) = e.hom ≫ image.ι g := image.eq_fac h
  rw [he, ← Category.assoc, e.inv_hom_id, Category.id_comp]

/-- The actual monic inclusion of consecutive homology images. -/
def dualResolutionTailHomologyStep (p n : ℤ) :
    (K.dualResolutionTailHomologyImage (p + 1) n : D) ⟶
      (K.dualResolutionTailHomologyImage p n : D) :=
  Subobject.ofLE _ _ (K.dualResolutionTailHomologyImage_antitone n (by omega))

instance dualResolutionTailHomologyStep_mono (p n : ℤ) :
    Mono (K.dualResolutionTailHomologyStep p n) := by
  dsimp only [dualResolutionTailHomologyStep]
  infer_instance

/-- The compatibility triangle is the native subobject inclusion law. -/
@[reassoc]
theorem dualResolutionTailHomologyStep_toTotal (p n : ℤ) :
    K.dualResolutionTailHomologyStep p n ≫ (K.dualResolutionTailHomologyImage p n).arrow =
      (K.dualResolutionTailHomologyImage (p + 1) n).arrow :=
  Subobject.ofLE_arrow _

/-- The actual graded homology object of the chosen product-tail filtration. -/
def dualResolutionTailHomologyGraded (p n : ℤ) : D :=
  cokernel (K.dualResolutionTailHomologyStep p n)

/-- The actual finite quotient of two original product tails. The
entire integer resolution interval and original inclusion map are retained. -/
def dualResolutionFiniteTailQuotient (p r : ℤ) (hr : 0 ≤ r) : CochainComplex D ℤ :=
  cokernel (K.dualResolutionTailMap p (p + r) (by omega))

/-- The finite quotient projects to the original first layer by the
actual nested-tail factorization and native cokernel universal property. -/
def dualResolutionFiniteQuotientToFirstLayer (p r : ℤ) (hr : 1 ≤ r) :
    K.dualResolutionFiniteTailQuotient p r (by omega) ⟶
      cokernel (K.dualResolutionTailMap p (p + 1) (by omega)) :=
  cokernel.map (K.dualResolutionTailMap p (p + r) (by omega))
    (K.dualResolutionTailMap p (p + 1) (by omega))
    (K.dualResolutionTailMap (p + 1) (p + r) (by omega)) (𝟙 _) (by
      rw [Category.comp_id]
      exact (K.dualResolutionTailMap_comp p (p + 1) (p + r) (by omega) (by omega)).symm)

/-- The finite-tail cycle candidate is the actual cohomology image in
the first-layer quotient; identification with the same-S1 initial-page
cycle tower is a separate core proof obligation. -/
def dualResolutionFiniteQuotientHomologyImage (p r n : ℤ) (hr : 1 ≤ r) :
    Subobject ((cokernel (K.dualResolutionTailMap p (p + 1) (by omega))).homology n) :=
  Subobject.mk (image.ι
    (HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientToFirstLayer p r hr) n))

/-- The physical finite-quotient cohomology image is the image of the
actual native interval map, under both derived cokernel comparisons. -/
def dualResolutionFiniteQuotientImageIso (p r n : ℤ) (hr : 1 ≤ r) :
    image ((K.dualResolutionTailSpectralObject.H n).map
      (CategoryTheory.ComposableArrows.twoδ₁Toδ₀
        (homOfLE (show ((-(p + r) : ℤ) : EInt) ≤ ((-(p + 1) : ℤ) : EInt) by simp <;> omega))
        (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp <;> omega))
        (homOfLE (show ((-(p + r) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp <;> omega))
        (Subsingleton.elim _ _))) ≅
      image (HomologicalComplex.homologyMap
        (K.dualResolutionFiniteQuotientToFirstLayer p r hr) n) := by
  let f := (K.dualResolutionTailSpectralObject.H n).map
    (CategoryTheory.ComposableArrows.twoδ₁Toδ₀
      (homOfLE (show ((-(p + r) : ℤ) : EInt) ≤ ((-(p + 1) : ℤ) : EInt) by simp <;> omega))
      (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp <;> omega))
      (homOfLE (show ((-(p + r) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp <;> omega))
      (Subsingleton.elim _ _))
  let g := HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientToFirstLayer p r hr) n
  let e₁ := K.dualResolutionTailIntervalHomologyIso p (p + 1) n (by omega)
  let eᵣ := K.dualResolutionTailIntervalHomologyIso p (p + r) n (by omega)
  have h : f ≫ e₁.hom = eᵣ.hom ≫ g :=
    K.dualResolutionTailIntervalHomologyIso_projection
      p (p + 1) (p + r) n (by omega) (by omega)
  exact image.compIso f e₁.hom ≪≫ image.eqToIso h ≪≫ asIso (image.preComp eᵣ.hom g)

/-- The finite-image comparison retains its actual inclusion into
cohomology of the original first-layer quotient. -/
@[reassoc]
theorem dualResolutionFiniteQuotientImageIso_ι (p r n : ℤ) (hr : 1 ≤ r) :
    (K.dualResolutionFiniteQuotientImageIso p r n hr).hom ≫
        image.ι (HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientToFirstLayer p r hr) n) =
      image.ι ((K.dualResolutionTailSpectralObject.H n).map
        (CategoryTheory.ComposableArrows.twoδ₁Toδ₀
          (homOfLE (show ((-(p + r) : ℤ) : EInt) ≤ ((-(p + 1) : ℤ) : EInt) by simp <;> omega))
          (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp <;> omega))
          (homOfLE (show ((-(p + r) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp <;> omega))
          (Subsingleton.elim _ _))) ≫
        (K.dualResolutionTailIntervalHomologyIso p (p + 1) n (by omega)).hom := by
  dsimp only [dualResolutionFiniteQuotientImageIso, Iso.trans_hom, asIso_hom]
  rw [Category.assoc, Category.assoc, image.preComp_ι,
    ← Category.assoc, ← image.eq_fac, image.compIso_hom_comp_image_ι]

/-- The actual native bottom-interval cohomology image in the full
interval agrees with the physical tail cohomology image in the chosen total. -/
def dualResolutionTailHomologyImageIso (p n : ℤ) :
    image ((K.dualResolutionTailSpectralObject.H n).map
      (CategoryTheory.ComposableArrows.homMk₁ (𝟙 (⊥ : EInt))
        (homOfLE (show ((-p : ℤ) : EInt) ≤ ⊤ from le_top)) (by cat_disch))) ≅
      image (HomologicalComplex.homologyMap (K.dualResolutionTailInclusion p) n) := by
  let f := (K.dualResolutionTailSpectralObject.H n).map
    (CategoryTheory.ComposableArrows.homMk₁ (𝟙 (⊥ : EInt))
      (homOfLE (show ((-p : ℤ) : EInt) ≤ ⊤ from le_top)) (by cat_disch))
  let g := HomologicalComplex.homologyMap (K.dualResolutionTailInclusion p) n
  let e₁ := K.dualResolutionTailSpectralObjectFullIso n
  let eᵣ := K.dualResolutionTailBottomIntervalHomologyIso p n
  have h : f ≫ e₁.hom = eᵣ.hom ≫ g := K.dualResolutionTailBottomIntervalHomologyIso_toTotal p n
  exact image.compIso f e₁.hom ≪≫ image.eqToIso h ≪≫ asIso (image.preComp eᵣ.hom g)

/-- The actual native/physical tail-image comparison retains the
inclusion into cohomology of the same original chosen product total. -/
@[reassoc]
theorem dualResolutionTailHomologyImageIso_ι (p n : ℤ) :
    (K.dualResolutionTailHomologyImageIso p n).hom ≫
        image.ι (HomologicalComplex.homologyMap (K.dualResolutionTailInclusion p) n) =
      image.ι ((K.dualResolutionTailSpectralObject.H n).map
        (CategoryTheory.ComposableArrows.homMk₁ (𝟙 (⊥ : EInt))
          (homOfLE (show ((-p : ℤ) : EInt) ≤ ⊤ from le_top)) (by cat_disch))) ≫
        (K.dualResolutionTailSpectralObjectFullIso n).hom := by
  dsimp only [dualResolutionTailHomologyImageIso, Iso.trans_hom, asIso_hom]
  rw [Category.assoc, Category.assoc, image.preComp_ι,
    ← Category.assoc, ← image.eq_fac, image.compIso_hom_comp_image_ι]

/-- The native bottom-interval image, transported by the actual full
interval comparison, is precisely the physical homology-image filtration piece. -/
theorem dualResolutionTailHomologyImage_eq_native (p n : ℤ) :
    Subobject.mk (image.ι ((K.dualResolutionTailSpectralObject.H n).map
      (CategoryTheory.ComposableArrows.homMk₁ (𝟙 (⊥ : EInt))
        (homOfLE (show ((-p : ℤ) : EInt) ≤ ⊤ from le_top)) (by cat_disch))) ≫
          (K.dualResolutionTailSpectralObjectFullIso n).hom) =
      K.dualResolutionTailHomologyImage p n := by
  exact Subobject.mk_eq_mk_of_comm _ _ (K.dualResolutionTailHomologyImageIso p n)
    (K.dualResolutionTailHomologyImageIso_ι p n)

/-- The selected native full-interval image is the actual physical
tail-image filtration piece, through the original cohomology-image iso
and the native subobject representative iso. -/
def dualResolutionStableImagePhysicalIso (p n : ℤ) :
    K.dualResolutionTailSpectralObject.stableIntervalStepImage n ((-p : ℤ) : EInt) ≅
      (K.dualResolutionTailHomologyImage p n : D) :=
  K.dualResolutionTailHomologyImageIso p n ≪≫
    (Subobject.underlyingIso
      (image.ι (HomologicalComplex.homologyMap (K.dualResolutionTailInclusion p) n))).symm

/-- The actual native/physical image comparison retains the map
into cohomology of the original chosen product total. -/
@[reassoc]
theorem dualResolutionStableImagePhysicalIso_arrow (p n : ℤ) :
    (K.dualResolutionStableImagePhysicalIso p n).hom ≫
        (K.dualResolutionTailHomologyImage p n).arrow =
      image.ι (K.dualResolutionTailSpectralObject.stableIntervalStepToAbutment
        n ((-p : ℤ) : EInt)) ≫
          (K.dualResolutionTailSpectralObjectFullIso n).hom := by
  dsimp only [dualResolutionStableImagePhysicalIso, Iso.trans_hom, Iso.symm_hom,
    dualResolutionTailHomologyImage]
  rw [Category.assoc, Subobject.underlyingIso_arrow]
  exact K.dualResolutionTailHomologyImageIso_ι p n

/-- Both consecutive physical image maps are transported from the
actual native ordered image map, preserving their maps into the SAME
chosen product-total cohomology object. -/
@[reassoc]
theorem dualResolutionStableImagePhysicalIso_step (p n : ℤ) :
    K.dualResolutionTailSpectralObject.stableIntervalImageMap n
        (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp) ≫
          (K.dualResolutionStableImagePhysicalIso p n).hom =
      (K.dualResolutionStableImagePhysicalIso (p + 1) n).hom ≫
        K.dualResolutionTailHomologyStep p n := by
  apply (cancel_mono (K.dualResolutionTailHomologyImage p n).arrow).1
  rw [Category.assoc, dualResolutionStableImagePhysicalIso_arrow,
    ← Category.assoc,
    CategoryTheory.Abelian.SpectralObject.stableIntervalImageMap_comp_ι,
    Category.assoc, dualResolutionTailHomologyStep_toTotal,
    dualResolutionStableImagePhysicalIso_arrow]

/-- The native full-endpoint interval is the graded object of the
actual chosen product-tail homology filtration. Both image pieces and
their consecutive inclusion are transported through their original maps.
No infinite-page or obstruction-vanishing outcome is assumed. -/
def dualResolutionFullIntervalTailHomologyGradedIso (p n : ℤ) :
    K.dualResolutionTailSpectralObject.stableIntervalObj n
        (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp) ≅
      K.dualResolutionTailHomologyGraded p n :=
  K.dualResolutionTailSpectralObject.stableIntervalImageCokernelIso n
      (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp) ≪≫
    cokernel.mapIso _ _ (K.dualResolutionStableImagePhysicalIso (p + 1) n)
      (K.dualResolutionStableImagePhysicalIso p n)
      (K.dualResolutionStableImagePhysicalIso_step p n)

/-- The actual finite quotient transition for two original interval
lengths, induced by the original nested-tail inclusion. -/
def dualResolutionFiniteQuotientTransition (p r s : ℤ)
    (hr : 0 ≤ r) (hrs : r ≤ s) :
    K.dualResolutionFiniteTailQuotient p s (by omega) ⟶
      K.dualResolutionFiniteTailQuotient p r hr :=
  cokernel.map (K.dualResolutionTailMap p (p + s) (by omega))
    (K.dualResolutionTailMap p (p + r) (by omega))
    (K.dualResolutionTailMap (p + r) (p + s) (by omega)) (𝟙 _) (by
      rw [Category.comp_id]
      exact (K.dualResolutionTailMap_comp p (p + r) (p + s) (by omega) (by omega)).symm)

/-- Every finite quotient transition retains its actual quotient projection. -/
@[reassoc]
theorem dualResolutionFiniteQuotientTransition_π (p r s : ℤ)
    (hr : 0 ≤ r) (hrs : r ≤ s) :
    cokernel.π (K.dualResolutionTailMap p (p + s) (by omega)) ≫
        K.dualResolutionFiniteQuotientTransition p r s hr hrs =
      cokernel.π (K.dualResolutionTailMap p (p + r) (by omega)) := by
  simp only [dualResolutionFiniteQuotientTransition, cokernel.map, cokernel.π_desc,
    Category.id_comp]

/-- The actual finite quotient transition is epic, by cancellation of
its original epic quotient projection. -/
instance dualResolutionFiniteQuotientTransition_epi (p r s : ℤ)
    (hr : 0 ≤ r) (hrs : r ≤ s) :
    Epi (K.dualResolutionFiniteQuotientTransition p r s hr hrs) :=
  epi_of_epi_fac (K.dualResolutionFiniteQuotientTransition_π p r s hr hrs)

/-- Identity finite quotient transitions are the original identity map. -/
@[simp]
theorem dualResolutionFiniteQuotientTransition_refl (p r : ℤ) (hr : 0 ≤ r) :
    K.dualResolutionFiniteQuotientTransition p r r hr le_rfl = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (K.dualResolutionTailMap p (p + r) (by omega)))).1
  rw [dualResolutionFiniteQuotientTransition_π, Category.comp_id]

/-- Successive finite quotient transitions are the same original direct
transition, by their actual quotient universal properties. -/
@[reassoc]
theorem dualResolutionFiniteQuotientTransition_comp (p r s t : ℤ)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hst : s ≤ t) :
    K.dualResolutionFiniteQuotientTransition p s t (by omega) hst ≫
        K.dualResolutionFiniteQuotientTransition p r s hr hrs =
      K.dualResolutionFiniteQuotientTransition p r t hr (le_trans hrs hst) := by
  apply (cancel_epi (cokernel.π (K.dualResolutionTailMap p (p + t) (by omega)))).1
  rw [← Category.assoc, dualResolutionFiniteQuotientTransition_π,
    dualResolutionFiniteQuotientTransition_π, dualResolutionFiniteQuotientTransition_π]

/-- Projection to the original first layer commutes with the actual
finite quotient transition. -/
@[reassoc]
theorem dualResolutionFiniteQuotientTransition_firstLayer (p r s : ℤ)
    (hr : 1 ≤ r) (hrs : r ≤ s) :
    K.dualResolutionFiniteQuotientTransition p r s (by omega) hrs ≫
        K.dualResolutionFiniteQuotientToFirstLayer p r hr =
      K.dualResolutionFiniteQuotientToFirstLayer p s (by omega) := by
  apply (cancel_epi (cokernel.π (K.dualResolutionTailMap p (p + s) (by omega)))).1
  rw [← Category.assoc, dualResolutionFiniteQuotientTransition_π]
  simp only [dualResolutionFiniteQuotientToFirstLayer, cokernel.map,
    cokernel.π_desc, Category.id_comp]

/-- The actual finite-quotient homology images decrease with the number
of retained resolution columns, by the original projection factorization. -/
theorem dualResolutionFiniteQuotientHomologyImage_antitone (p r s n : ℤ)
    (hr : 1 ≤ r) (hrs : r ≤ s) :
    K.dualResolutionFiniteQuotientHomologyImage p s n (by omega) ≤
      K.dualResolutionFiniteQuotientHomologyImage p r n hr := by
  let f := HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientToFirstLayer p r hr) n
  let g := HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientToFirstLayer p s (by omega)) n
  let t := HomologicalComplex.homologyMap
    (K.dualResolutionFiniteQuotientTransition p r s (by omega) hrs) n
  have h : t ≫ f = g := by
    rw [← HomologicalComplex.homologyMap_comp, dualResolutionFiniteQuotientTransition_firstLayer]
  change Subobject.mk (image.ι g) ≤ Subobject.mk (image.ι f)
  let e := image.eqToIso h
  apply Subobject.mk_le_mk_of_comm (e.inv ≫ image.preComp t f)
  rw [Category.assoc, image.preComp_ι]
  have he : image.ι (t ≫ f) = e.hom ≫ image.ι g := image.eq_fac h
  rw [he, ← Category.assoc, e.inv_hom_id, Category.id_comp]

/-- The original adjacent-tail inclusion induces the actual map
between equal-length physical quotient intervals. The later endpoint
map is retained, rather than identifying the two finite intervals. -/
def dualResolutionFiniteQuotientAdjacentTailMap (p r : ℤ) (hr : 0 ≤ r) :
    K.dualResolutionFiniteTailQuotient (p + 1) r hr ⟶
      K.dualResolutionFiniteTailQuotient p r hr :=
  cokernel.map (K.dualResolutionTailMap (p + 1) (p + 1 + r) (by omega))
    (K.dualResolutionTailMap p (p + r) (by omega))
    (K.dualResolutionTailMap (p + r) (p + 1 + r) (by omega))
    (K.dualResolutionTailMap p (p + 1) (by omega)) (by
      rw [K.dualResolutionTailMap_comp p (p + 1) (p + 1 + r) (by omega) (by omega),
        K.dualResolutionTailMap_comp p (p + r) (p + 1 + r) (by omega) (by omega)])

/-- The adjacent-tail quotient map retains both actual physical
quotient projections and the original tail inclusion. -/
@[reassoc]
theorem dualResolutionFiniteQuotientAdjacentTailMap_π (p r : ℤ) (hr : 0 ≤ r) :
    cokernel.π (K.dualResolutionTailMap (p + 1) (p + 1 + r) (by omega)) ≫
        K.dualResolutionFiniteQuotientAdjacentTailMap p r hr =
      K.dualResolutionTailMap p (p + 1) (by omega) ≫
        cokernel.π (K.dualResolutionTailMap p (p + r) (by omega)) := by
  simp only [dualResolutionFiniteQuotientAdjacentTailMap, cokernel.map, cokernel.π_desc]

/-- The actual adjacent-tail quotient maps preserve every original
finite quotient transition. -/
@[reassoc]
theorem dualResolutionFiniteQuotientAdjacentTailMap_transition (p r s : ℤ)
    (hr : 0 ≤ r) (hrs : r ≤ s) :
    K.dualResolutionFiniteQuotientTransition (p + 1) r s hr hrs ≫
        K.dualResolutionFiniteQuotientAdjacentTailMap p r hr =
      K.dualResolutionFiniteQuotientAdjacentTailMap p s (by omega) ≫
        K.dualResolutionFiniteQuotientTransition p r s hr hrs := by
  apply (cancel_epi (cokernel.π (K.dualResolutionTailMap (p + 1) (p + 1 + s) (by omega)))).1
  rw [← Category.assoc, dualResolutionFiniteQuotientTransition_π,
    dualResolutionFiniteQuotientAdjacentTailMap_π,
    ← Category.assoc, dualResolutionFiniteQuotientAdjacentTailMap_π,
    Category.assoc, dualResolutionFiniteQuotientTransition_π]

/-- The actual countable tower of finite quotients of the same product
tail. Every transition is induced by the original later-tail inclusion. -/
def dualResolutionFiniteQuotientTower (p : ℤ) : ℕᵒᵖ ⥤ CochainComplex D ℤ :=
  CategoryTheory.Functor.ofOpSequence
    (X := fun k : ℕ => K.dualResolutionFiniteTailQuotient p (1 + (k : ℤ)) (by omega))
    (fun k => K.dualResolutionFiniteQuotientTransition p
      (1 + (k : ℤ)) (1 + ((k + 1 : ℕ) : ℤ)) (by omega) (by omega))

/-- The actual quotient maps of the chosen product tail form a cone
over its finite-quotient tower. This is the cone whose limit property
must be proved from the original product-coordinate universal property. -/
def dualResolutionFiniteQuotientCone (p : ℤ) :
    Cone (K.dualResolutionFiniteQuotientTower p) where
  pt := K.dualResolutionTail p
  π := CategoryTheory.NatTrans.ofOpSequence
    (fun k => cokernel.π (K.dualResolutionTailMap p (p + (1 + (k : ℤ))) (by omega)))
    (fun k => by
      dsimp only [dualResolutionFiniteQuotientTransition]
      simp only [cokernel.map, cokernel.π_desc, Category.id_comp])

/-- The chosen quotient cone retains each original physical quotient
projection, at every finite length. -/
@[reassoc]
theorem dualResolutionFiniteQuotientCone_π (p : ℤ) (k : ℕ) :
    (K.dualResolutionFiniteQuotientCone p).π.app (Opposite.op k) =
      cokernel.π (K.dualResolutionTailMap p (p + (1 + (k : ℤ))) (by omega)) := rfl

/-- Every tower map is the original direct physical quotient
transition, by naturality and the epic original quotient projection. -/
theorem dualResolutionFiniteQuotientTower_map (p : ℤ) (i j : ℕ) (h : i ≤ j) :
    (K.dualResolutionFiniteQuotientTower p).map (homOfLE h).op =
      K.dualResolutionFiniteQuotientTransition p
        (1 + (i : ℤ)) (1 + (j : ℤ)) (by omega) (by omega) := by
  apply (cancel_epi (cokernel.π (K.dualResolutionTailMap p (p + (1 + (j : ℤ))) (by omega)))).1
  have hn := ((K.dualResolutionFiniteQuotientCone p).π.naturality (homOfLE h).op).symm
  simpa only [CategoryTheory.Functor.const_map, Category.id_comp,
    dualResolutionFiniteQuotientCone_π, dualResolutionFiniteQuotientTransition_π] using hn

/-- A diagonal coordinate below the upper finite cutoff factors through
the actual physical quotient in that degree. The factor uses the evaluated
cokernel cofork, not an assumed finite-prefix model. -/
def dualResolutionFiniteQuotientDegreeProjection (p r q s n : ℤ)
    (hr : 0 ≤ r) (h : q + s = n) (hs : s < p + r) :
    (K.dualResolutionFiniteTailQuotient p r hr).X n ⟶ Opposite.unop ((K.X q).X s) := by
  let f := K.dualResolutionTailMap p (p + r) (by omega)
  have hw : f.f n ≫ K.dualResolutionTailDegreeProjection p q s n h = 0 := by
    rw [K.dualResolutionTailDegreeProjection_naturality p (p + r) q s n (by omega) h]
    exact K.dualResolutionTailDegreeProjection_eq_zero (p + r) q s n h hs
  let c := (CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f)).map
    (HomologicalComplex.eval D (ComplexShape.up ℤ) n)
  let hc := CokernelCofork.mapIsColimit
    (CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f))
    (cokernelIsCokernel f) (HomologicalComplex.eval D (ComplexShape.up ℤ) n)
  exact hc.desc (CokernelCofork.ofπ (K.dualResolutionTailDegreeProjection p q s n h) hw)

/-- The actual finite-quotient coordinate map recovers the original
product-tail coordinate after the original quotient projection. -/
@[reassoc]
theorem dualResolutionFiniteQuotientDegreeProjection_π (p r q s n : ℤ)
    (hr : 0 ≤ r) (h : q + s = n) (hs : s < p + r) :
    (cokernel.π (K.dualResolutionTailMap p (p + r) (by omega))).f n ≫
        K.dualResolutionFiniteQuotientDegreeProjection p r q s n hr h hs =
      K.dualResolutionTailDegreeProjection p q s n h := by
  dsimp only [dualResolutionFiniteQuotientDegreeProjection]
  exact IsColimit.fac _ _ WalkingParallelPair.one

/-- Physical quotient transitions retain every coordinate common to
the two actual finite intervals. -/
@[reassoc]
theorem dualResolutionFiniteQuotientDegreeProjection_transition
    (p r t q s n : ℤ) (hr : 0 ≤ r) (hrt : r ≤ t)
    (h : q + s = n) (hs : s < p + r) :
    (K.dualResolutionFiniteQuotientTransition p r t hr hrt).f n ≫
        K.dualResolutionFiniteQuotientDegreeProjection p r q s n hr h hs =
      K.dualResolutionFiniteQuotientDegreeProjection p t q s n (by omega) h (by omega) := by
  apply (cancel_epi ((cokernel.π (K.dualResolutionTailMap p (p + t) (by omega))).f n)).1
  have hπ : (cokernel.π (K.dualResolutionTailMap p (p + t) (by omega))).f n ≫
      (K.dualResolutionFiniteQuotientTransition p r t hr hrt).f n =
        (cokernel.π (K.dualResolutionTailMap p (p + r) (by omega))).f n := by
    simpa only [HomologicalComplex.comp_f] using congrArg (fun φ => φ.f n)
      (K.dualResolutionFiniteQuotientTransition_π p r t hr hrt)
  rw [← Category.assoc, hπ, dualResolutionFiniteQuotientDegreeProjection_π,
    dualResolutionFiniteQuotientDegreeProjection_π]

/-- The complementary actual degreewise tail projection descends
through the evaluated physical cokernel, giving its degreewise section. -/
def dualResolutionFiniteQuotientDegreeSection (p r n : ℤ) (hr : 0 ≤ r) :
    (K.dualResolutionFiniteTailQuotient p r hr).X n ⟶ (K.dualResolutionTail p).X n := by
  let f := K.dualResolutionTailMap p (p + r) (by omega)
  let ρ := K.dualResolutionTailDegreeRetraction p (p + r) n
  let e := 𝟙 ((K.dualResolutionTail p).X n) - ρ ≫ f.f n
  have hw : f.f n ≫ e = 0 := by
    dsimp only [e]
    rw [comp_sub, Category.comp_id, ← Category.assoc,
      K.dualResolutionTailDegreeRetraction_inclusion p (p + r) n (by omega),
      Category.id_comp, sub_self]
  let hc := CokernelCofork.mapIsColimit
    (CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f))
    (cokernelIsCokernel f) (HomologicalComplex.eval D (ComplexShape.up ℤ) n)
  exact hc.desc (CokernelCofork.ofπ e hw)

/-- The section followed after the original quotient projection is
the actual complementary degreewise tail projection. -/
@[reassoc]
theorem dualResolutionFiniteQuotientDegreeSection_π (p r n : ℤ) (hr : 0 ≤ r) :
    (cokernel.π (K.dualResolutionTailMap p (p + r) (by omega))).f n ≫
        K.dualResolutionFiniteQuotientDegreeSection p r n hr =
      𝟙 ((K.dualResolutionTail p).X n) -
        K.dualResolutionTailDegreeRetraction p (p + r) n ≫
          (K.dualResolutionTailMap p (p + r) (by omega)).f n := by
  dsimp only [dualResolutionFiniteQuotientDegreeSection]
  exact IsColimit.fac _ _ WalkingParallelPair.one

/-- The actual degreewise finite-quotient section is a section of
the original physical quotient projection. -/
@[reassoc]
theorem dualResolutionFiniteQuotientDegreeSection_projection (p r n : ℤ) (hr : 0 ≤ r) :
    K.dualResolutionFiniteQuotientDegreeSection p r n hr ≫
        (cokernel.π (K.dualResolutionTailMap p (p + r) (by omega))).f n =
      𝟙 ((K.dualResolutionFiniteTailQuotient p r hr).X n) := by
  let f := K.dualResolutionTailMap p (p + r) (by omega)
  let π := (cokernel.π f).f n
  have hz : f.f n ≫ π = 0 := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
      congrArg (fun φ => φ.f n) (cokernel.condition f)
  apply (cancel_epi π).1
  rw [← Category.assoc, dualResolutionFiniteQuotientDegreeSection_π]
  simp only [sub_comp, Category.id_comp, Category.assoc, hz, comp_zero, sub_zero]

/-- Every coordinate retained by the finite physical quotient is
recovered by its actual degreewise section. -/
@[reassoc]
theorem dualResolutionFiniteQuotientDegreeSection_coordinate
    (p r q s n : ℤ) (hr : 0 ≤ r) (h : q + s = n) (hs : s < p + r) :
    K.dualResolutionFiniteQuotientDegreeSection p r n hr ≫
        K.dualResolutionTailDegreeProjection p q s n h =
      K.dualResolutionFiniteQuotientDegreeProjection p r q s n hr h hs := by
  apply (cancel_epi ((cokernel.π (K.dualResolutionTailMap p (p + r) (by omega))).f n)).1
  rw [← Category.assoc, dualResolutionFiniteQuotientDegreeSection_π,
    dualResolutionFiniteQuotientDegreeProjection_π]
  simp only [sub_comp, Category.id_comp, Category.assoc,
    K.dualResolutionTailDegreeProjection_naturality,
    K.dualResolutionTailDegreeProjection_eq_zero (p + r) q s n h hs,
    comp_zero, sub_zero]

/-- Every coordinate omitted by the finite physical quotient is
zero after its actual degreewise section. -/
@[reassoc]
theorem dualResolutionFiniteQuotientDegreeSection_coordinate_eq_zero
    (p r q s n : ℤ) (hr : 0 ≤ r) (h : q + s = n) (hs : p + r ≤ s) :
    K.dualResolutionFiniteQuotientDegreeSection p r n hr ≫
        K.dualResolutionTailDegreeProjection p q s n h = 0 := by
  obtain ⟨m, rfl⟩ := Int.le.dest hs
  obtain rfl : q = n - (p + r + (m : ℤ)) := by omega
  apply (cancel_epi ((cokernel.π (K.dualResolutionTailMap p (p + r) (by omega))).f n)).1
  rw [← Category.assoc, dualResolutionFiniteQuotientDegreeSection_π]
  simp only [sub_comp, Category.id_comp, Category.assoc,
    K.dualResolutionTailDegreeProjection_naturality,
    K.dualResolutionTailDegreeRetraction_projection, sub_self, comp_zero]

/-- The retained actual diagonal coordinates jointly determine a map
into the physical finite quotient, by its original degreewise section. -/
theorem dualResolutionFiniteQuotientDegree_hom_ext (p r n : ℤ) (hr : 0 ≤ r) {A : D}
    {f g : A ⟶ (K.dualResolutionFiniteTailQuotient p r hr).X n}
    (hfg : ∀ q s : ℤ, ∀ h : q + s = n, ∀ hs : s < p + r,
      f ≫ K.dualResolutionFiniteQuotientDegreeProjection p r q s n hr h hs =
        g ≫ K.dualResolutionFiniteQuotientDegreeProjection p r q s n hr h hs) : f = g := by
  let σ := K.dualResolutionFiniteQuotientDegreeSection p r n hr
  letI : Mono σ := mono_of_mono_fac (K.dualResolutionFiniteQuotientDegreeSection_projection p r n hr)
  apply (cancel_mono σ).1
  apply K.dualResolutionTailDegree_hom_ext p n
  intro q s h
  by_cases hs : s < p + r
  · simpa only [Category.assoc, σ,
      K.dualResolutionFiniteQuotientDegreeSection_coordinate p r q s n hr h hs] using hfg q s h hs
  · simp only [Category.assoc, σ,
      K.dualResolutionFiniteQuotientDegreeSection_coordinate_eq_zero p r q s n hr h (by omega),
      comp_zero]

/-- The actual finite-prefix diagonal family, padded only by zero
objects after its specified finite length. -/
def dualResolutionFiniteQuotientDegreeRowFamily (p n : ℤ) (r m : ℕ) : D :=
  if _ : m < r then K.dualResolutionTailDegreeRowFamily p n m else 0

/-- The physical finite quotient with its actual retained coordinate
maps is a fan over the finite-prefix row family. -/
def dualResolutionFiniteQuotientDegreeFan (p n : ℤ) (r : ℕ) :
    Fan (K.dualResolutionFiniteQuotientDegreeRowFamily p n r) :=
  Fan.mk ((K.dualResolutionFiniteTailQuotient p (r : ℤ) (by omega)).X n)
    (fun m => if hm : m < r then
      K.dualResolutionFiniteQuotientDegreeProjection
        p (r : ℤ) (n - (p + (m : ℤ))) (p + (m : ℤ)) n (by omega) (by omega) (by omega) ≫
          eqToHom (show K.dualResolutionTailDegreeRowFamily p n m =
            K.dualResolutionFiniteQuotientDegreeRowFamily p n r m by
              simp only [dualResolutionFiniteQuotientDegreeRowFamily, dif_pos hm])
    else 0)

/-- The physical finite quotient is the actual finite-prefix product.
Existence uses the original tail product fan followed by the physical
quotient; uniqueness uses the actual degreewise cokernel section. -/
def dualResolutionFiniteQuotientDegreeFanIsLimit (p n : ℤ) (r : ℕ) :
    IsLimit (K.dualResolutionFiniteQuotientDegreeFan p n r) := by
  let extend (s : Fan (K.dualResolutionFiniteQuotientDegreeRowFamily p n r)) :
      Fan (K.dualResolutionTailDegreeRowFamily p n) :=
    Fan.mk s.pt (fun m => if hm : m < r then s.π.app (Discrete.mk m) ≫
      eqToHom (show K.dualResolutionFiniteQuotientDegreeRowFamily p n r m =
        K.dualResolutionTailDegreeRowFamily p n m by
          simp only [dualResolutionFiniteQuotientDegreeRowFamily, dif_pos hm]) else 0)
  let lift (s : Fan (K.dualResolutionFiniteQuotientDegreeRowFamily p n r)) :
      s.pt ⟶ (K.dualResolutionFiniteTailQuotient p (r : ℤ) (by omega)).X n :=
    (K.dualResolutionTailDegreeFanIsLimit p n).lift (extend s) ≫
      (cokernel.π (K.dualResolutionTailMap p (p + (r : ℤ)) (by omega))).f n
  have hfac (s : Fan (K.dualResolutionFiniteQuotientDegreeRowFamily p n r)) (m : ℕ) :
      lift s ≫ (K.dualResolutionFiniteQuotientDegreeFan p n r).π.app (Discrete.mk m) =
        s.π.app (Discrete.mk m) := by
    by_cases hm : m < r
    · have ht := (K.dualResolutionTailDegreeFanIsLimit p n).fac (extend s) (Discrete.mk m)
      have hh := congrArg (fun f => f ≫ eqToHom
        (show K.dualResolutionTailDegreeRowFamily p n m =
          K.dualResolutionFiniteQuotientDegreeRowFamily p n r m by
            simp only [dualResolutionFiniteQuotientDegreeRowFamily, dif_pos hm])) ht
      simpa only [lift, extend, dualResolutionFiniteQuotientDegreeFan,
        dif_pos hm, Category.assoc, dualResolutionFiniteQuotientDegreeProjection_π,
        eqToHom_trans, eqToHom_refl, Category.comp_id] using hh
    · simp only [dualResolutionFiniteQuotientDegreeFan, dif_neg hm, comp_zero]
      exact (isZero_zero D).eq_of_tgt _ _
  refine { lift := lift, fac := ?_, uniq := ?_ }
  · intro s j
    cases j with
    | mk m => exact hfac s m
  · intro s f hf
    apply K.dualResolutionFiniteQuotientDegree_hom_ext p (r : ℤ) n (by omega)
    intro q t h ht
    by_cases hp : p ≤ t
    · obtain ⟨m, rfl⟩ := Int.le.dest hp
      obtain rfl : q = n - (p + (m : ℤ)) := by omega
      have hm : m < r := by omega
      have hh := (hf (Discrete.mk m)).trans (hfac s m).symm
      have hcoord := congrArg (fun f => f ≫ eqToHom
        (show K.dualResolutionFiniteQuotientDegreeRowFamily p n r m =
          K.dualResolutionTailDegreeRowFamily p n m by
            simp only [dualResolutionFiniteQuotientDegreeRowFamily, dif_pos hm])) hh
      simpa only [dualResolutionFiniteQuotientDegreeFan, dif_pos hm, Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id] using hcoord
    · have hz : K.dualResolutionFiniteQuotientDegreeProjection p (r : ℤ) q t n
          (by omega) h ht = 0 := by
        apply (cancel_epi ((cokernel.π (K.dualResolutionTailMap p (p + (r : ℤ)) (by omega))).f n)).1
        rw [dualResolutionFiniteQuotientDegreeProjection_π,
          K.dualResolutionTailDegreeProjection_eq_zero p q t n h (by omega), comp_zero]
      rw [hz, comp_zero, comp_zero]

/-- The actual finite quotient maps jointly determine a map to the
chosen product-total tail. This is the uniqueness clause for its genuine
finite-quotient limit cone, derived from the original diagonal projections. -/
theorem dualResolutionFiniteQuotientCone_hom_ext (p : ℤ) {A : CochainComplex D ℤ}
    {f g : A ⟶ K.dualResolutionTail p}
    (hfg : ∀ k : ℕ, f ≫ (K.dualResolutionFiniteQuotientCone p).π.app (Opposite.op k) =
      g ≫ (K.dualResolutionFiniteQuotientCone p).π.app (Opposite.op k)) : f = g := by
  ext n
  apply K.dualResolutionTailDegree_hom_ext p n
  intro q s h
  let k := (s - p).toNat
  have hs : s < p + (1 + (k : ℤ)) := by dsimp only [k]; omega
  let π := K.dualResolutionFiniteQuotientDegreeProjection
    p (1 + (k : ℤ)) q s n (by omega) h hs
  have hh := congrArg (fun φ => φ.f n) (hfg k)
  simp only [dualResolutionFiniteQuotientCone_π, HomologicalComplex.comp_f] at hh
  have hcoord := congrArg (fun φ => φ ≫ π) hh
  simpa only [Category.assoc, π, dualResolutionFiniteQuotientDegreeProjection_π] using hcoord

/-- In each actual degree, compatible physical finite-quotient maps
lift uniquely through the original product-coordinate universal property. -/
def dualResolutionFiniteQuotientConeEvalIsLimit (p n : ℤ) :
    IsLimit ((HomologicalComplex.eval D (ComplexShape.up ℤ) n).mapCone
      (K.dualResolutionFiniteQuotientCone p)) := by
  let F := K.dualResolutionFiniteQuotientTower p ⋙
    HomologicalComplex.eval D (ComplexShape.up ℤ) n
  let rowCone (s : Cone F) : Fan (K.dualResolutionTailDegreeRowFamily p n) :=
    Fan.mk s.pt (fun m => s.π.app (Opposite.op m) ≫
      K.dualResolutionFiniteQuotientDegreeProjection
        p (1 + (m : ℤ)) (n - (p + (m : ℤ))) (p + (m : ℤ)) n
        (by omega) (by omega) (by omega))
  let lift (s : Cone F) : s.pt ⟶ (K.dualResolutionTail p).X n :=
    (K.dualResolutionTailDegreeFanIsLimit p n).lift (rowCone s)
  have hrow (s : Cone F) (m : ℕ) :
      lift s ≫ K.dualResolutionTailDegreeProjection
        p (n - (p + (m : ℤ))) (p + (m : ℤ)) n (by omega) =
      s.π.app (Opposite.op m) ≫
        K.dualResolutionFiniteQuotientDegreeProjection
          p (1 + (m : ℤ)) (n - (p + (m : ℤ))) (p + (m : ℤ)) n
          (by omega) (by omega) (by omega) :=
    (K.dualResolutionTailDegreeFanIsLimit p n).fac (rowCone s) (Discrete.mk m)
  have hfac (s : Cone F) (k : ℕ) :
      lift s ≫ (cokernel.π (K.dualResolutionTailMap p (p + (1 + (k : ℤ))) (by omega))).f n =
        s.π.app (Opposite.op k) := by
    apply K.dualResolutionFiniteQuotientDegree_hom_ext p (1 + (k : ℤ)) n (by omega)
    intro q t h ht
    by_cases hp : p ≤ t
    · obtain ⟨m, rfl⟩ := Int.le.dest hp
      obtain rfl : q = n - (p + (m : ℤ)) := by omega
      have hm : m ≤ k := by omega
      calc
        (lift s ≫ (cokernel.π (K.dualResolutionTailMap p
            (p + (1 + (k : ℤ))) (by omega))).f n) ≫
            K.dualResolutionFiniteQuotientDegreeProjection
              p (1 + (k : ℤ)) (n - (p + (m : ℤ))) (p + (m : ℤ)) n
              (by omega) h ht =
          lift s ≫ K.dualResolutionTailDegreeProjection
            p (n - (p + (m : ℤ))) (p + (m : ℤ)) n h := by
              rw [Category.assoc, dualResolutionFiniteQuotientDegreeProjection_π]
        _ = s.π.app (Opposite.op m) ≫
            K.dualResolutionFiniteQuotientDegreeProjection
              p (1 + (m : ℤ)) (n - (p + (m : ℤ))) (p + (m : ℤ)) n
              (by omega) h (by omega) := hrow s m
        _ = s.π.app (Opposite.op k) ≫ F.map (homOfLE hm).op ≫
            K.dualResolutionFiniteQuotientDegreeProjection
              p (1 + (m : ℤ)) (n - (p + (m : ℤ))) (p + (m : ℤ)) n
              (by omega) h (by omega) := by rw [← Category.assoc, s.w]
        _ = s.π.app (Opposite.op k) ≫
            (K.dualResolutionFiniteQuotientTransition p
              (1 + (m : ℤ)) (1 + (k : ℤ)) (by omega) (by omega)).f n ≫
            K.dualResolutionFiniteQuotientDegreeProjection
              p (1 + (m : ℤ)) (n - (p + (m : ℤ))) (p + (m : ℤ)) n
              (by omega) h (by omega) := by
                simp only [F, CategoryTheory.Functor.comp_map, HomologicalComplex.eval_map,
                  dualResolutionFiniteQuotientTower_map]
        _ = s.π.app (Opposite.op k) ≫
            K.dualResolutionFiniteQuotientDegreeProjection
              p (1 + (k : ℤ)) (n - (p + (m : ℤ))) (p + (m : ℤ)) n
              (by omega) h ht := by
                rw [Category.assoc, dualResolutionFiniteQuotientDegreeProjection_transition]
    · have hz : K.dualResolutionFiniteQuotientDegreeProjection
          p (1 + (k : ℤ)) q t n (by omega) h ht = 0 := by
        apply (cancel_epi ((cokernel.π (K.dualResolutionTailMap p
          (p + (1 + (k : ℤ))) (by omega))).f n)).1
        rw [dualResolutionFiniteQuotientDegreeProjection_π,
          K.dualResolutionTailDegreeProjection_eq_zero p q t n h (by omega), comp_zero]
      rw [hz, comp_zero, comp_zero]
  refine { lift := lift, fac := ?_, uniq := ?_ }
  · intro s j
    cases j with
    | op k => exact hfac s k
  · intro s f hf
    apply K.dualResolutionTailDegree_hom_ext p n
    intro q t h
    let k := (t - p).toNat
    have ht : t < p + (1 + (k : ℤ)) := by dsimp only [k]; omega
    have hh := (hf (Opposite.op k)).trans (hfac s k).symm
    have hcoord := congrArg (fun f => f ≫
      K.dualResolutionFiniteQuotientDegreeProjection
        p (1 + (k : ℤ)) q t n (by omega) h ht) hh
    simpa only [Category.assoc, dualResolutionFiniteQuotientCone_π,
      CategoryTheory.Functor.mapCone_π_app, HomologicalComplex.eval_map,
      dualResolutionFiniteQuotientDegreeProjection_π] using hcoord

/-- The original chosen product-total tail is the genuine limit of
its physical finite-quotient tower, with every original quotient map retained. -/
def dualResolutionFiniteQuotientConeIsLimit (p : ℤ) :
    IsLimit (K.dualResolutionFiniteQuotientCone p) :=
  HomologicalComplex.isLimitOfEval (K.dualResolutionFiniteQuotientTower p)
    (K.dualResolutionFiniteQuotientCone p)
    (fun n => K.dualResolutionFiniteQuotientConeEvalIsLimit p n)

section CountableProducts

variable [HasCountableProducts D]

/-- The actual countable product of the physical finite quotients
of the same chosen product-total tail. -/
def dualResolutionFiniteQuotientRoosProduct (p : ℤ) : CochainComplex D ℤ :=
  ∏ᶜ (fun k : ℕ => K.dualResolutionFiniteTailQuotient p (1 + (k : ℤ)) (by omega))

/-- The original adjacent-tail quotient maps induce the actual map
between the two countable physical quotient products. -/
def dualResolutionFiniteQuotientRoosAdjacentTailMap (p : ℤ) :
    K.dualResolutionFiniteQuotientRoosProduct (p + 1) ⟶
      K.dualResolutionFiniteQuotientRoosProduct p :=
  Pi.lift (fun k => Pi.π (fun j : ℕ =>
    K.dualResolutionFiniteTailQuotient (p + 1) (1 + (j : ℤ)) (by omega)) k ≫
      K.dualResolutionFiniteQuotientAdjacentTailMap p (1 + (k : ℤ)) (by omega))

/-- The actual shift map in the finite-quotient product, using each
original adjacent quotient transition. -/
def dualResolutionFiniteQuotientRoosShift (p : ℤ) :
    K.dualResolutionFiniteQuotientRoosProduct p ⟶ K.dualResolutionFiniteQuotientRoosProduct p :=
  Pi.lift (fun k =>
    Pi.π (fun j : ℕ => K.dualResolutionFiniteTailQuotient p (1 + (j : ℤ)) (by omega)) (k + 1) ≫
      (K.dualResolutionFiniteQuotientTower p).map (homOfLE (Nat.le_succ k)).op)

/-- The countable difference map is identity minus the actual finite
quotient shift. Its cokernel on cohomology records the obstruction rather
than an assumed vanishing or convergence outcome. -/
def dualResolutionFiniteQuotientRoosDifference (p : ℤ) :
    K.dualResolutionFiniteQuotientRoosProduct p ⟶ K.dualResolutionFiniteQuotientRoosProduct p :=
  𝟙 _ - K.dualResolutionFiniteQuotientRoosShift p

/-- The original quotient cone maps the actual chosen tail into the
countable finite-quotient product with all original projections retained. -/
def dualResolutionFiniteQuotientRoosInclusion (p : ℤ) :
    K.dualResolutionTail p ⟶ K.dualResolutionFiniteQuotientRoosProduct p :=
  Pi.lift (fun k => (K.dualResolutionFiniteQuotientCone p).π.app (Opposite.op k))

/-- The original chosen quotient cone lies in the kernel of the
actual countable difference map. -/
@[reassoc]
theorem dualResolutionFiniteQuotientRoosInclusion_difference (p : ℤ) :
    K.dualResolutionFiniteQuotientRoosInclusion p ≫
      K.dualResolutionFiniteQuotientRoosDifference p = 0 := by
  apply Pi.hom_ext
  intro k
  simp only [dualResolutionFiniteQuotientRoosDifference, comp_sub, Category.comp_id,
    sub_comp, dualResolutionFiniteQuotientRoosShift, dualResolutionFiniteQuotientRoosInclusion,
    Category.assoc, Pi.lift_π, Pi.lift_π_assoc, zero_comp]
  rw [dualResolutionFiniteQuotientTower_map,
    dualResolutionFiniteQuotientCone_π, dualResolutionFiniteQuotientCone_π,
    dualResolutionFiniteQuotientTransition_π, sub_self]

/-- The original adjacent-tail quotient maps preserve the actual
countable product shift. -/
@[reassoc]
theorem dualResolutionFiniteQuotientRoosAdjacentTailMap_shift (p : ℤ) :
    K.dualResolutionFiniteQuotientRoosShift (p + 1) ≫
        K.dualResolutionFiniteQuotientRoosAdjacentTailMap p =
      K.dualResolutionFiniteQuotientRoosAdjacentTailMap p ≫
        K.dualResolutionFiniteQuotientRoosShift p := by
  apply Pi.hom_ext
  intro k
  simp only [dualResolutionFiniteQuotientRoosShift,
    dualResolutionFiniteQuotientRoosAdjacentTailMap, Category.assoc,
    Pi.lift_π, Pi.lift_π_assoc]
  rw [dualResolutionFiniteQuotientTower_map, dualResolutionFiniteQuotientTower_map,
    ← Category.assoc, dualResolutionFiniteQuotientAdjacentTailMap_transition,
    Category.assoc]

/-- The actual adjacent-tail map preserves the original countable
difference, so its cohomology obstruction map is well-defined. -/
@[reassoc]
theorem dualResolutionFiniteQuotientRoosAdjacentTailMap_difference (p : ℤ) :
    K.dualResolutionFiniteQuotientRoosDifference (p + 1) ≫
        K.dualResolutionFiniteQuotientRoosAdjacentTailMap p =
      K.dualResolutionFiniteQuotientRoosAdjacentTailMap p ≫
        K.dualResolutionFiniteQuotientRoosDifference p := by
  simp only [dualResolutionFiniteQuotientRoosDifference, sub_comp, comp_sub,
    Category.id_comp, Category.comp_id]
  rw [dualResolutionFiniteQuotientRoosAdjacentTailMap_shift]

/-- The original adjacent-tail inclusion and every original quotient
projection commute with the actual countable-product map. -/
@[reassoc]
theorem dualResolutionFiniteQuotientRoosAdjacentTailMap_inclusion (p : ℤ) :
    K.dualResolutionTailMap p (p + 1) (by omega) ≫
        K.dualResolutionFiniteQuotientRoosInclusion p =
      K.dualResolutionFiniteQuotientRoosInclusion (p + 1) ≫
        K.dualResolutionFiniteQuotientRoosAdjacentTailMap p := by
  apply Pi.hom_ext
  intro k
  simp only [dualResolutionFiniteQuotientRoosInclusion,
    dualResolutionFiniteQuotientRoosAdjacentTailMap, Category.assoc,
    Pi.lift_π, Pi.lift_π_assoc]
  rw [dualResolutionFiniteQuotientCone_π, dualResolutionFiniteQuotientCone_π,
    dualResolutionFiniteQuotientAdjacentTailMap_π]
/-- A morphism killed by the actual countable difference gives a
compatible cone of its original finite quotient coordinates. -/
def dualResolutionFiniteQuotientRoosCycleCone (p : ℤ) {A : CochainComplex D ℤ}
    (x : A ⟶ K.dualResolutionFiniteQuotientRoosProduct p)
    (hx : x ≫ K.dualResolutionFiniteQuotientRoosDifference p = 0) :
    Cone (K.dualResolutionFiniteQuotientTower p) where
  pt := A
  π := CategoryTheory.NatTrans.ofOpSequence
    (fun k => x ≫ Pi.π
      (fun j : ℕ => K.dualResolutionFiniteTailQuotient p (1 + (j : ℤ)) (by omega)) k)
    (fun k => by
      have hh := congrArg (fun f => f ≫ Pi.π
        (fun j : ℕ => K.dualResolutionFiniteTailQuotient p (1 + (j : ℤ)) (by omega)) k) hx
      simp only [dualResolutionFiniteQuotientRoosDifference, comp_sub, Category.comp_id,
        sub_comp, dualResolutionFiniteQuotientRoosShift, Category.assoc,
        Pi.lift_π, Pi.lift_π_assoc, zero_comp] at hh
      simpa only [dualResolutionFiniteQuotientTower,
        CategoryTheory.Functor.ofOpSequence_map_homOfLE_succ] using
        (sub_eq_zero.mp hh).symm)

/-- The same chosen product-total tail is the actual kernel of the
countable difference, by its physical finite-quotient limit cone. -/
def dualResolutionFiniteQuotientRoosKernelIsLimit (p : ℤ) :
    IsLimit (KernelFork.ofι (K.dualResolutionFiniteQuotientRoosInclusion p)
      (K.dualResolutionFiniteQuotientRoosInclusion_difference p)) := by
  let hc := K.dualResolutionFiniteQuotientConeIsLimit p
  let lift {A : CochainComplex D ℤ}
      (x : A ⟶ K.dualResolutionFiniteQuotientRoosProduct p)
      (hx : x ≫ K.dualResolutionFiniteQuotientRoosDifference p = 0) :
      A ⟶ K.dualResolutionTail p :=
    hc.lift (K.dualResolutionFiniteQuotientRoosCycleCone p x hx)
  refine KernelFork.IsLimit.ofι
    (K.dualResolutionFiniteQuotientRoosInclusion p)
    (K.dualResolutionFiniteQuotientRoosInclusion_difference p) lift ?_ ?_
  · intro A x hx
    apply Pi.hom_ext
    intro k
    simp only [Category.assoc, dualResolutionFiniteQuotientRoosInclusion, Pi.lift_π]
    exact hc.fac (K.dualResolutionFiniteQuotientRoosCycleCone p x hx) (Opposite.op k)
  · intro A x hx m hm
    apply hc.hom_ext
    intro j
    cases j with
    | op k =>
        have hh := congrArg (fun f => f ≫ Pi.π
          (fun i : ℕ => K.dualResolutionFiniteTailQuotient p (1 + (i : ℤ)) (by omega)) k) hm
        simp only [Category.assoc, dualResolutionFiniteQuotientRoosInclusion, Pi.lift_π] at hh
        exact hh.trans (hc.fac (K.dualResolutionFiniteQuotientRoosCycleCone p x hx) (Opposite.op k)).symm

/-- The actual chosen tail, product and countable difference map
form the physical Roos short complex. Exactness and its cohomology
obstruction computation are separate proof obligations. -/
def dualResolutionFiniteQuotientRoosShortComplex (p : ℤ) :
    CategoryTheory.ShortComplex (CochainComplex D ℤ) :=
  CategoryTheory.ShortComplex.mk
    (K.dualResolutionFiniteQuotientRoosInclusion p)
    (K.dualResolutionFiniteQuotientRoosDifference p)
    (K.dualResolutionFiniteQuotientRoosInclusion_difference p)

/-- The original adjacent-tail inclusion induces the actual morphism
between the two physical countable difference short complexes. -/
def dualResolutionFiniteQuotientRoosAdjacentTailShortComplexMap (p : ℤ) :
    K.dualResolutionFiniteQuotientRoosShortComplex (p + 1) ⟶
      K.dualResolutionFiniteQuotientRoosShortComplex p where
  τ₁ := K.dualResolutionTailMap p (p + 1) (by omega)
  τ₂ := K.dualResolutionFiniteQuotientRoosAdjacentTailMap p
  τ₃ := K.dualResolutionFiniteQuotientRoosAdjacentTailMap p
  comm₁₂ := (K.dualResolutionFiniteQuotientRoosAdjacentTailMap_inclusion p).symm
  comm₂₃ := K.dualResolutionFiniteQuotientRoosAdjacentTailMap_difference p

/-- The actual degree-`n` projection from the finite-quotient product
to its `k`th original quotient. -/
def dualResolutionFiniteQuotientRoosDegreeProjection (p n : ℤ) (k : ℕ) :
    (K.dualResolutionFiniteQuotientRoosProduct p).X n ⟶
      (K.dualResolutionFiniteTailQuotient p (1 + (k : ℤ)) (by omega)).X n :=
  (Pi.π (fun j : ℕ => K.dualResolutionFiniteTailQuotient p (1 + (j : ℤ)) (by omega)) k).f n

/-- Evaluation of the actual complex product is a limiting degreewise
fan, by native preservation of products by complex evaluation. -/
def dualResolutionFiniteQuotientRoosDegreeFanIsLimit (p n : ℤ) :
    IsLimit (Fan.mk ((K.dualResolutionFiniteQuotientRoosProduct p).X n)
      (fun k => K.dualResolutionFiniteQuotientRoosDegreeProjection p n k)) :=
  (Fan.isLimitMapConeEquiv (HomologicalComplex.eval D (ComplexShape.up ℤ) n)
    (fun k : ℕ => K.dualResolutionFiniteTailQuotient p (1 + (k : ℤ)) (by omega))
    (Fan.mk (K.dualResolutionFiniteQuotientRoosProduct p)
      (Pi.π (fun k : ℕ => K.dualResolutionFiniteTailQuotient p (1 + (k : ℤ)) (by omega))))
        (isLimitOfPreserves (HomologicalComplex.eval D (ComplexShape.up ℤ) n)
          (productIsProduct (fun k : ℕ =>
            K.dualResolutionFiniteTailQuotient p (1 + (k : ℤ)) (by omega))))

/-- A degreewise section of the actual adjacent quotient transition,
formed from the physical quotient section and the next quotient projection. -/
def dualResolutionFiniteQuotientRoosTransitionDegreeSection (p n : ℤ) (k : ℕ) :
    (K.dualResolutionFiniteTailQuotient p (1 + (k : ℤ)) (by omega)).X n ⟶
      (K.dualResolutionFiniteTailQuotient p (1 + ((k + 1 : ℕ) : ℤ)) (by omega)).X n :=
  K.dualResolutionFiniteQuotientDegreeSection p (1 + (k : ℤ)) n (by omega) ≫
    (cokernel.π (K.dualResolutionTailMap p (p + (1 + ((k + 1 : ℕ) : ℤ))) (by omega))).f n

/-- The derived degreewise section retains the original adjacent
transition and splits it in that actual degree. -/
@[reassoc]
theorem dualResolutionFiniteQuotientRoosTransitionDegreeSection_map
    (p n : ℤ) (k : ℕ) :
    K.dualResolutionFiniteQuotientRoosTransitionDegreeSection p n k ≫
        ((K.dualResolutionFiniteQuotientTower p).map (homOfLE (Nat.le_succ k)).op).f n = 𝟙 _ := by
  have hπ := congrArg (fun φ => φ.f n)
    (K.dualResolutionFiniteQuotientTransition_π p
      (1 + (k : ℤ)) (1 + ((k + 1 : ℕ) : ℤ)) (by omega) (by omega))
  simp only [HomologicalComplex.comp_f] at hπ
  dsimp only [dualResolutionFiniteQuotientRoosTransitionDegreeSection]
  rw [dualResolutionFiniteQuotientTower_map, Category.assoc, hπ,
    dualResolutionFiniteQuotientDegreeSection_projection]

/-- The actual recursive coordinate solution of the countable
difference equation. It uses only the derived physical degreewise sections. -/
def dualResolutionFiniteQuotientRoosDegreeSolution (p n : ℤ) :
    ∀ k : ℕ, (K.dualResolutionFiniteQuotientRoosProduct p).X n ⟶
      (K.dualResolutionFiniteTailQuotient p (1 + (k : ℤ)) (by omega)).X n
  | 0 => 0
  | k + 1 =>
      (K.dualResolutionFiniteQuotientRoosDegreeSolution p n k -
        K.dualResolutionFiniteQuotientRoosDegreeProjection p n k) ≫
          K.dualResolutionFiniteQuotientRoosTransitionDegreeSection p n k

/-- The actual degreewise solution induces a section of the
countable difference map through its original product fan. -/
def dualResolutionFiniteQuotientRoosDifferenceDegreeSection (p n : ℤ) :
    (K.dualResolutionFiniteQuotientRoosProduct p).X n ⟶
      (K.dualResolutionFiniteQuotientRoosProduct p).X n :=
  Fan.IsLimit.lift (K.dualResolutionFiniteQuotientRoosDegreeFanIsLimit p n)
    (fun k => K.dualResolutionFiniteQuotientRoosDegreeSolution p n k)

@[reassoc]
theorem dualResolutionFiniteQuotientRoosDifferenceDegreeSection_projection
    (p n : ℤ) (k : ℕ) :
    K.dualResolutionFiniteQuotientRoosDifferenceDegreeSection p n ≫
        K.dualResolutionFiniteQuotientRoosDegreeProjection p n k =
      K.dualResolutionFiniteQuotientRoosDegreeSolution p n k :=
  Fan.IsLimit.fac (K.dualResolutionFiniteQuotientRoosDegreeFanIsLimit p n) _ k

/-- The original countable difference has its actual coordinate
formula after evaluation, retaining the original quotient transition. -/
@[reassoc]
theorem dualResolutionFiniteQuotientRoosDifference_degree_projection
    (p n : ℤ) (k : ℕ) :
    (K.dualResolutionFiniteQuotientRoosDifference p).f n ≫
        K.dualResolutionFiniteQuotientRoosDegreeProjection p n k =
      K.dualResolutionFiniteQuotientRoosDegreeProjection p n k -
        K.dualResolutionFiniteQuotientRoosDegreeProjection p n (k + 1) ≫
          ((K.dualResolutionFiniteQuotientTower p).map (homOfLE (Nat.le_succ k)).op).f n := by
  have hs : (K.dualResolutionFiniteQuotientRoosShift p).f n ≫
      K.dualResolutionFiniteQuotientRoosDegreeProjection p n k =
        K.dualResolutionFiniteQuotientRoosDegreeProjection p n (k + 1) ≫
          ((K.dualResolutionFiniteQuotientTower p).map (homOfLE (Nat.le_succ k)).op).f n := by
    simpa only [dualResolutionFiniteQuotientRoosShift,
      dualResolutionFiniteQuotientRoosDegreeProjection, HomologicalComplex.comp_f] using
      congrArg (fun φ => φ.f n) (Pi.lift_π (fun j =>
        Pi.π (fun i : ℕ => K.dualResolutionFiniteTailQuotient p (1 + (i : ℤ)) (by omega)) (j + 1) ≫
          (K.dualResolutionFiniteQuotientTower p).map (homOfLE (Nat.le_succ j)).op) k)
  change (𝟙 _ - (K.dualResolutionFiniteQuotientRoosShift p).f n) ≫ _ = _
  rw [sub_comp, Category.id_comp, hs]

/-- The actual recursive solution splits the countable difference
in every degree; no vanishing of a cohomology obstruction is assumed. -/
@[reassoc]
theorem dualResolutionFiniteQuotientRoosDifferenceDegreeSection_map (p n : ℤ) :
    K.dualResolutionFiniteQuotientRoosDifferenceDegreeSection p n ≫
        (K.dualResolutionFiniteQuotientRoosDifference p).f n = 𝟙 _ := by
  apply Fan.IsLimit.hom_ext (K.dualResolutionFiniteQuotientRoosDegreeFanIsLimit p n)
  intro k
  rw [Category.assoc, dualResolutionFiniteQuotientRoosDifference_degree_projection,
    comp_sub, dualResolutionFiniteQuotientRoosDifferenceDegreeSection_projection,
    ← Category.assoc, dualResolutionFiniteQuotientRoosDifferenceDegreeSection_projection]
  simp only [dualResolutionFiniteQuotientRoosDegreeSolution]
  rw [Category.assoc, dualResolutionFiniteQuotientRoosTransitionDegreeSection_map,
    Category.comp_id, sub_sub_cancel, Category.id_comp]

instance dualResolutionFiniteQuotientRoosDifference_epi (p : ℤ) :
    Epi (K.dualResolutionFiniteQuotientRoosDifference p) := by
  apply HomologicalComplex.epi_of_epi_f
  intro n
  exact epi_of_epi_fac (K.dualResolutionFiniteQuotientRoosDifferenceDegreeSection_map p n)

/-- The actual physical countable difference sequence is short exact:
its kernel is the same chosen product tail and its epimorphism is split
degreewise by the actual recursively constructed quotient sections. -/
theorem dualResolutionFiniteQuotientRoosShortComplex_shortExact (p : ℤ) :
    (K.dualResolutionFiniteQuotientRoosShortComplex p).ShortExact := by
  let hk := K.dualResolutionFiniteQuotientRoosKernelIsLimit p
  refine
    { exact := CategoryTheory.ShortComplex.exact_of_f_is_kernel _ hk
      mono_f := mono_of_isLimit_fork hk
      epi_g := K.dualResolutionFiniteQuotientRoosDifference_epi p }

/-- The actual cohomology obstruction sequence: the cokernel of the
previous product-cohomology difference maps to cohomology of the same
chosen tail, which maps to the kernel of the current difference. No
identification with a product of cohomology groups is assumed here. -/
def dualResolutionFiniteQuotientMilnorShortComplex (p n : ℤ) : CategoryTheory.ShortComplex D := by
  let hs := K.dualResolutionFiniteQuotientRoosShortComplex_shortExact p
  let hrel : (ComplexShape.up ℤ).Rel (n - 1) n := by change n - 1 + 1 = n; omega
  let δ := hs.δ (n - 1) n hrel
  let b₀ := HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientRoosDifference p) (n - 1)
  let g := HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientRoosInclusion p) n
  let b₁ := HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientRoosDifference p) n
  have w₀ : b₀ ≫ δ = 0 := hs.comp_δ (n - 1) n hrel
  have w₁ : δ ≫ g = 0 := hs.δ_comp (n - 1) n hrel
  have w₂ : g ≫ b₁ = 0 := by
    rw [← HomologicalComplex.homologyMap_comp,
      dualResolutionFiniteQuotientRoosInclusion_difference, HomologicalComplex.homologyMap_zero]
  let u := cokernel.desc b₀ δ w₀
  let v := kernel.lift b₁ g w₂
  exact CategoryTheory.ShortComplex.mk u v (by
    apply (cancel_epi (cokernel.π b₀)).1
    apply (cancel_mono (kernel.ι b₁)).1
    simpa only [u, v, Category.assoc, cokernel.π_desc_assoc, kernel.lift_ι,
      zero_comp, comp_zero] using w₁)

/-- The actual obstruction sequence is short exact, by the native
cohomology sequence of the constructed physical Roos short exact complex. -/
theorem dualResolutionFiniteQuotientMilnorShortComplex_shortExact (p n : ℤ) :
    (K.dualResolutionFiniteQuotientMilnorShortComplex p n).ShortExact := by
  let hs := K.dualResolutionFiniteQuotientRoosShortComplex_shortExact p
  let hrel : (ComplexShape.up ℤ).Rel (n - 1) n := by change n - 1 + 1 = n; omega
  let δ := hs.δ (n - 1) n hrel
  let b₀ := HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientRoosDifference p) (n - 1)
  let g := HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientRoosInclusion p) n
  let b₁ := HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientRoosDifference p) n
  have w₀ : b₀ ≫ δ = 0 := hs.comp_δ (n - 1) n hrel
  have w₁ : δ ≫ g = 0 := hs.δ_comp (n - 1) n hrel
  have w₂ : g ≫ b₁ = 0 := by
    rw [← HomologicalComplex.homologyMap_comp,
      dualResolutionFiniteQuotientRoosInclusion_difference, HomologicalComplex.homologyMap_zero]
  let u := cokernel.desc b₀ δ w₀
  let v := kernel.lift b₁ g w₂
  have wug : u ≫ g = 0 := by
    apply (cancel_epi (cokernel.π b₀)).1
    simpa only [u, Category.assoc, cokernel.π_desc_assoc, comp_zero] using w₁
  let A := CategoryTheory.ShortComplex.mk u g wug
  let S := CategoryTheory.ShortComplex.mk δ g w₁
  let φ : S ⟶ A :=
    { τ₁ := cokernel.π b₀
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by simp only [S, A, u, Category.comp_id, cokernel.π_desc]
      comm₂₃ := by simp only [S, A, Category.id_comp, Category.comp_id] }
  have hA : A.Exact := (CategoryTheory.ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1
    (hs.homology_exact₁ (n - 1) n hrel)
  let T := K.dualResolutionFiniteQuotientMilnorShortComplex p n
  let ψ : T ⟶ A :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := kernel.ι b₁
      comm₁₂ := by simp only [T, dualResolutionFiniteQuotientMilnorShortComplex, A,
        Category.id_comp, Category.comp_id]
      comm₂₃ := by simp only [T, dualResolutionFiniteQuotientMilnorShortComplex, A,
        v, kernel.lift_ι, Category.id_comp] }
  refine
    { exact := (CategoryTheory.ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).2 hA
      mono_f := ?_
      epi_g := ?_ }
  · exact (hs.homology_exact₃ (n - 1) n hrel).mono_cokernelDesc
  · exact (hs.homology_exact₂ n).epi_kernelLift

/-- The actual adjacent-tail map preserves the cohomology
differences of the two physical countable products. -/
@[reassoc]
theorem dualResolutionFiniteQuotientRoosAdjacentTailMap_homology_difference (p n : ℤ) :
    HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientRoosDifference (p + 1)) n ≫
        HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientRoosAdjacentTailMap p) n =
      HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientRoosAdjacentTailMap p) n ≫
        HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientRoosDifference p) n := by
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    dualResolutionFiniteQuotientRoosAdjacentTailMap_difference]

/-- The actual obstruction map between adjacent physical tails is
induced by their original countable product map. No injectivity is assumed. -/
def dualResolutionFiniteQuotientMilnorObstructionMap (p n : ℤ) :
    cokernel (HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientRoosDifference (p + 1)) n) ⟶
      cokernel (HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientRoosDifference p) n) :=
  cokernel.map _ _
    (HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientRoosAdjacentTailMap p) n)
    (HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientRoosAdjacentTailMap p) n)
    (K.dualResolutionFiniteQuotientRoosAdjacentTailMap_homology_difference p n)

/-- The actual inverse-cohomology kernel map between adjacent tails,
with the original countable product maps retained. -/
def dualResolutionFiniteQuotientMilnorKernelMap (p n : ℤ) :
    kernel (HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientRoosDifference (p + 1)) n) ⟶
      kernel (HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientRoosDifference p) n) :=
  kernel.map _ _
    (HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientRoosAdjacentTailMap p) n)
    (HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientRoosAdjacentTailMap p) n)
    (K.dualResolutionFiniteQuotientRoosAdjacentTailMap_homology_difference p n)

/-- The original adjacent-tail inclusion gives the actual morphism
between the two computed Milnor obstruction sequences. -/
def dualResolutionFiniteQuotientMilnorAdjacentTailMap (p n : ℤ) :
    K.dualResolutionFiniteQuotientMilnorShortComplex (p + 1) n ⟶
      K.dualResolutionFiniteQuotientMilnorShortComplex p n := by
  let hs := K.dualResolutionFiniteQuotientRoosShortComplex_shortExact (p + 1)
  let ht := K.dualResolutionFiniteQuotientRoosShortComplex_shortExact p
  let hrel : (ComplexShape.up ℤ).Rel (n - 1) n := by change n - 1 + 1 = n; omega
  refine
    { τ₁ := K.dualResolutionFiniteQuotientMilnorObstructionMap p (n - 1)
      τ₂ := HomologicalComplex.homologyMap (K.dualResolutionTailMap p (p + 1) (by omega)) n
      τ₃ := K.dualResolutionFiniteQuotientMilnorKernelMap p n
      comm₁₂ := ?_
      comm₂₃ := ?_ }
  · apply (cancel_epi (cokernel.π
      (HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientRoosDifference (p + 1)) (n - 1)))).1
    simp only [dualResolutionFiniteQuotientMilnorShortComplex,
      dualResolutionFiniteQuotientMilnorObstructionMap, cokernel.map,
      Category.assoc, cokernel.π_desc_assoc, cokernel.π_desc]
    exact HomologicalComplex.HomologySequence.δ_naturality
      (K.dualResolutionFiniteQuotientRoosAdjacentTailShortComplexMap p) hs ht (n - 1) n hrel
  · apply (cancel_mono (kernel.ι
      (HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientRoosDifference p) n))).1
    simp only [dualResolutionFiniteQuotientMilnorShortComplex,
      dualResolutionFiniteQuotientMilnorKernelMap, kernel.map,
      Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc]
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      dualResolutionFiniteQuotientRoosAdjacentTailMap_inclusion]

/-- The actual kernel of the adjacent-tail obstruction map records
the remaining possible failure of coherent first-layer image lifting. -/
def dualResolutionFiniteQuotientMilnorAdjacentObstructionKernel (p n : ℤ) : D :=
  kernel (K.dualResolutionFiniteQuotientMilnorObstructionMap p n)

/-- The actual evaluated countable product agrees with the product
of the original quotient terms in that degree, with its native coordinate fan. -/
def dualResolutionFiniteQuotientRoosDegreeProductIso (p n : ℤ) :
    (K.dualResolutionFiniteQuotientRoosProduct p).X n ≅
      ∏ᶜ (fun k : ℕ => (K.dualResolutionFiniteTailQuotient p (1 + (k : ℤ)) (by omega)).X n) :=
  (K.dualResolutionFiniteQuotientRoosDegreeFanIsLimit p n).conePointUniqueUpToIso
    (productIsProduct (fun k : ℕ =>
      (K.dualResolutionFiniteTailQuotient p (1 + (k : ℤ)) (by omega)).X n))

@[reassoc]
theorem dualResolutionFiniteQuotientRoosDegreeProductIso_projection
    (p n : ℤ) (k : ℕ) :
    (K.dualResolutionFiniteQuotientRoosDegreeProductIso p n).hom ≫
        Pi.π (fun j : ℕ => (K.dualResolutionFiniteTailQuotient p (1 + (j : ℤ)) (by omega)).X n) k =
      K.dualResolutionFiniteQuotientRoosDegreeProjection p n k :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk k)

/-- The actual three consecutive quotient terms and differentials,
as a short complex of diagrams in the original target category. -/
def dualResolutionFiniteQuotientProductShortComplex (p n : ℤ) :
    CategoryTheory.ShortComplex (Discrete ℕ ⥤ D) where
  X₁ := Discrete.functor (fun k =>
    (K.dualResolutionFiniteTailQuotient p (1 + (k : ℤ)) (by omega)).X (n - 1))
  X₂ := Discrete.functor (fun k =>
    (K.dualResolutionFiniteTailQuotient p (1 + (k : ℤ)) (by omega)).X n)
  X₃ := Discrete.functor (fun k =>
    (K.dualResolutionFiniteTailQuotient p (1 + (k : ℤ)) (by omega)).X (n + 1))
  f := Discrete.natTrans (fun j =>
    (K.dualResolutionFiniteTailQuotient p (1 + (j.as : ℤ)) (by omega)).d (n - 1) n)
  g := Discrete.natTrans (fun j =>
    (K.dualResolutionFiniteTailQuotient p (1 + (j.as : ℤ)) (by omega)).d n (n + 1))
  zero := by
    ext j
    exact (K.dualResolutionFiniteTailQuotient p (1 + (j.as : ℤ)) (by omega)).d_comp_d (n - 1) n (n + 1)

/-- The actual product-complex short complex agrees with the limit
of its original diagram short complex, retaining both actual differentials. -/
def dualResolutionFiniteQuotientProductShortComplexIso (p n : ℤ) :
    (K.dualResolutionFiniteQuotientRoosProduct p).sc' (n - 1) n (n + 1) ≅
      (K.dualResolutionFiniteQuotientProductShortComplex p n).map
        (lim (J := Discrete ℕ) (C := D)) := by
  let S := K.dualResolutionFiniteQuotientProductShortComplex p n
  let e₁ := K.dualResolutionFiniteQuotientRoosDegreeProductIso p (n - 1)
  let e₂ := K.dualResolutionFiniteQuotientRoosDegreeProductIso p n
  let e₃ := K.dualResolutionFiniteQuotientRoosDegreeProductIso p (n + 1)
  refine CategoryTheory.ShortComplex.isoMk e₁ e₂ e₃ ?_ ?_
  · apply Pi.hom_ext
    intro k
    rw [Category.assoc, dualResolutionFiniteQuotientRoosDegreeProductIso_projection,
      Category.assoc, limMap_π, ← Category.assoc,
      dualResolutionFiniteQuotientRoosDegreeProductIso_projection]
    exact ((Pi.π (fun j : ℕ =>
      K.dualResolutionFiniteTailQuotient p (1 + (j : ℤ)) (by omega)) k).comm (n - 1) n).symm
  · apply Pi.hom_ext
    intro k
    rw [Category.assoc, dualResolutionFiniteQuotientRoosDegreeProductIso_projection,
      Category.assoc, limMap_π, ← Category.assoc,
      dualResolutionFiniteQuotientRoosDegreeProductIso_projection]
    exact ((Pi.π (fun j : ℕ =>
      K.dualResolutionFiniteTailQuotient p (1 + (j : ℤ)) (by omega)) k).comm n (n + 1)).symm

section ExactCountableProducts

variable [CountableAB4Star D]

/-- The original adjacent physical tail inclusion and its quotient
form the actual short exact first-layer sequence. -/
def dualResolutionTailFirstLayerShortComplex (p : ℤ) :
    CategoryTheory.ShortComplex (CochainComplex D ℤ) :=
  CategoryTheory.ShortComplex.cokernelSequence (K.dualResolutionTailMap p (p + 1) (by omega))

theorem dualResolutionTailFirstLayerShortComplex_shortExact (p : ℤ) :
    (K.dualResolutionTailFirstLayerShortComplex p).ShortExact :=
  { exact := CategoryTheory.ShortComplex.cokernelSequence_exact _
    mono_f := K.dualResolutionTailMap_mono p (p + 1) (by omega)
    epi_g := inferInstance }

/-- The actual first-layer connecting map, retaining cohomology of
the original physical later tail rather than an inverse-limit outcome. -/
def dualResolutionTailFirstLayerConnecting (p n : ℤ) :
    (cokernel (K.dualResolutionTailMap p (p + 1) (by omega))).homology n ⟶
      (K.dualResolutionTail (p + 1)).homology (n + 1) :=
  (K.dualResolutionTailFirstLayerShortComplex_shortExact p).δ n (n + 1) rfl

/-- The actual first-layer cohomology image is the kernel of the
actual physical connecting map, by native short-exact homology. -/
def dualResolutionTailFirstLayerImageKernelIso (p n : ℤ) :
    image (HomologicalComplex.homologyMap
      (cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega))) n) ≅
      kernel (K.dualResolutionTailFirstLayerConnecting p n) := by
  let hs := K.dualResolutionTailFirstLayerShortComplex_shortExact p
  let S := CategoryTheory.ShortComplex.mk
    (HomologicalComplex.homologyMap (cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega))) n)
    (K.dualResolutionTailFirstLayerConnecting p n) (hs.comp_δ n (n + 1) rfl)
  have hS : S.Exact := hs.homology_exact₃ n (n + 1) rfl
  letI := hS.isIso_imageToKernel'
  exact asIso (CategoryTheory.imageToKernel' S.f S.g S.zero)

@[reassoc]
theorem dualResolutionTailFirstLayerImageKernelIso_inclusion (p n : ℤ) :
    (K.dualResolutionTailFirstLayerImageKernelIso p n).hom ≫
        kernel.ι (K.dualResolutionTailFirstLayerConnecting p n) =
      image.ι (HomologicalComplex.homologyMap
        (cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega))) n) := by
  simp only [dualResolutionTailFirstLayerImageKernelIso, asIso_hom,
    CategoryTheory.imageToKernel', kernel.lift_ι]

/-- The actual finite first-layer sequence at an arbitrary later cut:
the higher-tail quotient maps to the lower-tail quotient and then to the
same physical first layer. -/
def dualResolutionTailFirstLayerFiniteShortComplex (p b : ℤ) (hpb : p + 1 ≤ b) :
    CategoryTheory.ShortComplex (CochainComplex D ℤ) :=
  CategoryTheory.Abelian.cokernelTriangleSequence
    (K.dualResolutionTailMap (p + 1) b hpb)
    (K.dualResolutionTailMap p (p + 1) (by omega))
    (K.dualResolutionTailMap p b (by omega))
    (K.dualResolutionTailMap_comp p (p + 1) b (by omega) hpb)

theorem dualResolutionTailFirstLayerFiniteShortComplex_shortExact (p b : ℤ)
    (hpb : p + 1 ≤ b) :
    (K.dualResolutionTailFirstLayerFiniteShortComplex p b hpb).ShortExact :=
  CategoryTheory.Abelian.cokernelTriangleSequence_shortExact _ _ _ _

/-- The original physical quotient projections form the actual
morphism from the full first-layer sequence to its finite later-cut sequence. -/
def dualResolutionTailFirstLayerFiniteShortComplexMap (p b : ℤ) (hpb : p + 1 ≤ b) :
    K.dualResolutionTailFirstLayerShortComplex p ⟶
      K.dualResolutionTailFirstLayerFiniteShortComplex p b hpb where
  τ₁ := cokernel.π (K.dualResolutionTailMap (p + 1) b hpb)
  τ₂ := cokernel.π (K.dualResolutionTailMap p b (by omega))
  τ₃ := 𝟙 _
  comm₁₂ := by
    simp only [dualResolutionTailFirstLayerShortComplex,
      CategoryTheory.ShortComplex.cokernelSequence,
      dualResolutionTailFirstLayerFiniteShortComplex,
      CategoryTheory.Abelian.cokernelTriangleSequence,
      cokernel.map, cokernel.π_desc, Category.id_comp]
  comm₂₃ := by
    simp only [dualResolutionTailFirstLayerShortComplex,
      CategoryTheory.ShortComplex.cokernelSequence,
      dualResolutionTailFirstLayerFiniteShortComplex,
      CategoryTheory.Abelian.cokernelTriangleSequence,
      cokernel.map, cokernel.π_desc, Category.comp_id]

/-- Each original physical finite connecting map is the same full
connecting map followed by the original higher-tail quotient map. -/
@[reassoc]
theorem dualResolutionTailFirstLayerFiniteConnecting_eq (p b n : ℤ) (hpb : p + 1 ≤ b) :
    K.dualResolutionTailFirstLayerConnecting p n ≫
        HomologicalComplex.homologyMap (cokernel.π (K.dualResolutionTailMap (p + 1) b hpb)) (n + 1) =
      (K.dualResolutionTailFirstLayerFiniteShortComplex_shortExact p b hpb).δ n (n + 1) rfl := by
  have h := HomologicalComplex.HomologySequence.δ_naturality
    (K.dualResolutionTailFirstLayerFiniteShortComplexMap p b hpb)
    (K.dualResolutionTailFirstLayerShortComplex_shortExact p)
    (K.dualResolutionTailFirstLayerFiniteShortComplex_shortExact p b hpb) n (n + 1) rfl
  simpa only [dualResolutionTailFirstLayerFiniteShortComplexMap,
    HomologicalComplex.homologyMap_id, Category.id_comp] using h

/-- The physical finite cohomology image is the kernel of the actual
full first-layer connecting map followed by its original finite quotient.
This retains the map needed for the inverse-image obstruction comparison. -/
def dualResolutionTailFirstLayerFiniteImageKernelIso (p b n : ℤ) (hpb : p + 1 ≤ b) :
    image (HomologicalComplex.homologyMap
      (K.dualResolutionTailFirstLayerFiniteShortComplex p b hpb).g n) ≅
      kernel (K.dualResolutionTailFirstLayerConnecting p n ≫
        HomologicalComplex.homologyMap (cokernel.π (K.dualResolutionTailMap (p + 1) b hpb)) (n + 1)) := by
  let hs := K.dualResolutionTailFirstLayerFiniteShortComplex_shortExact p b hpb
  let S := CategoryTheory.ShortComplex.mk
    (HomologicalComplex.homologyMap (K.dualResolutionTailFirstLayerFiniteShortComplex p b hpb).g n)
    (hs.δ n (n + 1) rfl) (hs.comp_δ n (n + 1) rfl)
  have hS : S.Exact := hs.homology_exact₃ n (n + 1) rfl
  letI := hS.isIso_imageToKernel'
  let e := asIso (CategoryTheory.imageToKernel' S.f S.g S.zero)
  exact e ≪≫ kernel.mapIso _ _ (Iso.refl _) (Iso.refl _) (by
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    exact (K.dualResolutionTailFirstLayerFiniteConnecting_eq p b n hpb).symm)

/-- The finite physical first-layer image equals the kernel of the
original connecting map followed by the actual later-tail quotient.
The comparison preserves its inclusion into first-layer cohomology. -/
theorem dualResolutionFiniteQuotientHomologyImage_eq_connecting_kernel
    (p r n : ℤ) (hr : 1 ≤ r) :
    K.dualResolutionFiniteQuotientHomologyImage p r n hr =
      Subobject.mk (kernel.ι (K.dualResolutionTailFirstLayerConnecting p n ≫
        HomologicalComplex.homologyMap
          (cokernel.π (K.dualResolutionTailMap (p + 1) (p + r) (by omega))) (n + 1))) := by
  let e := K.dualResolutionTailFirstLayerFiniteImageKernelIso p (p + r) n (by omega)
  change Subobject.mk (image.ι (HomologicalComplex.homologyMap
      (K.dualResolutionTailFirstLayerFiniteShortComplex p (p + r) (by omega)).g n)) = _
  apply Subobject.mk_eq_mk_of_comm _ _ e
  simp only [e, dualResolutionTailFirstLayerFiniteImageKernelIso, Iso.trans_hom,
    Category.assoc, kernel.mapIso_hom, kernel.map, kernel.lift_ι,
    Iso.refl_hom, Category.comp_id, asIso_hom, CategoryTheory.imageToKernel']

/-- Under actual exact countable products in the TARGET category,
the product's cohomology agrees with the product of the original quotient
cohomology terms. The comparison is derived from native exact-functor
homology, rather than supplied as a model or limit premise. -/
def dualResolutionFiniteQuotientProductHomologyIso (p n : ℤ) :
    (K.dualResolutionFiniteQuotientRoosProduct p).homology n ≅
      ∏ᶜ (fun k : ℕ => (K.dualResolutionFiniteTailQuotient p (1 + (k : ℤ)) (by omega)).homology n) := by
  let S := K.dualResolutionFiniteQuotientProductShortComplex p n
  let L := lim (J := Discrete ℕ) (C := D)
  letI : L.PreservesHomology := inferInstance
  let e : S.homology ≅ Discrete.functor (fun k : ℕ =>
      (K.dualResolutionFiniteTailQuotient p (1 + (k : ℤ)) (by omega)).homology n) :=
    Discrete.natIso (fun j =>
      (S.mapHomologyIso (evaluation (Discrete ℕ) D j)).symm ≪≫
        ((K.dualResolutionFiniteTailQuotient p (1 + (j.as : ℤ)) (by omega)).homologyIsoSc'
          (n - 1) n (n + 1)
          ((ComplexShape.up ℤ).prev_eq' (by change n - 1 + 1 = n; omega))
          ((ComplexShape.up ℤ).next_eq' rfl)).symm)
  exact
    (K.dualResolutionFiniteQuotientRoosProduct p).homologyIsoSc' (n - 1) n (n + 1)
      ((ComplexShape.up ℤ).prev_eq' (by change n - 1 + 1 = n; omega))
      ((ComplexShape.up ℤ).next_eq' rfl) ≪≫
    CategoryTheory.ShortComplex.homologyMapIso
      (K.dualResolutionFiniteQuotientProductShortComplexIso p n) ≪≫
    S.mapHomologyIso L ≪≫ L.mapIso e

/-- The exact-product cohomology comparison retains every actual
original quotient projection, so it also retains the countable shift maps. -/
@[reassoc]
theorem dualResolutionFiniteQuotientProductHomologyIso_projection (p n : ℤ) (k : ℕ) :
    (K.dualResolutionFiniteQuotientProductHomologyIso p n).hom ≫
        Pi.π (fun j : ℕ =>
          (K.dualResolutionFiniteTailQuotient p (1 + (j : ℤ)) (by omega)).homology n) k =
      HomologicalComplex.homologyMap
        (Pi.π (fun j : ℕ => K.dualResolutionFiniteTailQuotient p (1 + (j : ℤ)) (by omega)) k) n := by
  let S := K.dualResolutionFiniteQuotientProductShortComplex p n
  let L := lim (J := Discrete ℕ) (C := D)
  let j := Discrete.mk k
  let E := evaluation (Discrete ℕ) D j
  letI : L.PreservesHomology := inferInstance
  let σ := S.mapNatTrans (lim.π j)
  let eS := K.dualResolutionFiniteQuotientProductShortComplexIso p n
  let π := Pi.π (fun i : ℕ => K.dualResolutionFiniteTailQuotient p (1 + (i : ℤ)) (by omega)) k
  let φ := (HomologicalComplex.shortComplexFunctor' D (ComplexShape.up ℤ) (n - 1) n (n + 1)).map π
  have hsquare : eS.hom ≫ σ = φ := by
    ext
    · exact K.dualResolutionFiniteQuotientRoosDegreeProductIso_projection p (n - 1) k
    · exact K.dualResolutionFiniteQuotientRoosDegreeProductIso_projection p n k
    · exact K.dualResolutionFiniteQuotientRoosDegreeProductIso_projection p (n + 1) k
  have hhom : CategoryTheory.ShortComplex.homologyMap eS.hom ≫
      CategoryTheory.ShortComplex.homologyMap σ = CategoryTheory.ShortComplex.homologyMap φ := by
    rw [← CategoryTheory.ShortComplex.homologyMap_comp, hsquare]
  have heval : (S.mapHomologyIso L).hom ≫ limit.π S.homology j =
      CategoryTheory.ShortComplex.homologyMap σ ≫ (S.mapHomologyIso E).hom := by
    have h := (lim.π j).app_homology S
    simpa only [L, E, σ, Category.assoc, Iso.hom_inv_id_assoc] using
      congrArg (fun f => (S.mapHomologyIso L).hom ≫ f) h
  dsimp only [dualResolutionFiniteQuotientProductHomologyIso, Iso.trans_hom,
    CategoryTheory.Functor.mapIso_hom]
  rw [Category.assoc, limMap_π]
  simp only [Discrete.natIso_app, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc (S.mapHomologyIso L).hom, heval]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, hhom]
  simp only [HomologicalComplex.homologyIsoSc'_eq_refl, Iso.refl_hom,
    Category.id_comp, Category.comp_id]
  rfl

/-- The actual countable difference on the product of finite-quotient
cohomology terms, using the original cohomology transition maps. -/
def dualResolutionFiniteQuotientCohomologyDifference (p n : ℤ) :
    (∏ᶜ (fun k : ℕ => (K.dualResolutionFiniteTailQuotient p (1 + (k : ℤ)) (by omega)).homology n)) ⟶
      ∏ᶜ (fun k : ℕ => (K.dualResolutionFiniteTailQuotient p (1 + (k : ℤ)) (by omega)).homology n) :=
  𝟙 _ - Pi.lift (fun k =>
    Pi.π (fun j : ℕ => (K.dualResolutionFiniteTailQuotient p (1 + (j : ℤ)) (by omega)).homology n) (k + 1) ≫
      HomologicalComplex.homologyMap
        ((K.dualResolutionFiniteQuotientTower p).map (homOfLE (Nat.le_succ k)).op) n)

/-- The original complex countable difference retains its actual
quotient-coordinate formula before applying cohomology. -/
@[reassoc]
theorem dualResolutionFiniteQuotientRoosDifference_projection (p : ℤ) (k : ℕ) :
    K.dualResolutionFiniteQuotientRoosDifference p ≫
        Pi.π (fun j : ℕ => K.dualResolutionFiniteTailQuotient p (1 + (j : ℤ)) (by omega)) k =
      Pi.π (fun j : ℕ => K.dualResolutionFiniteTailQuotient p (1 + (j : ℤ)) (by omega)) k -
        Pi.π (fun j : ℕ => K.dualResolutionFiniteTailQuotient p (1 + (j : ℤ)) (by omega)) (k + 1) ≫
          (K.dualResolutionFiniteQuotientTower p).map (homOfLE (Nat.le_succ k)).op := by
  simp only [dualResolutionFiniteQuotientRoosDifference, sub_comp, Category.id_comp,
    dualResolutionFiniteQuotientRoosShift, Pi.lift_π]

/-- The exact-product cohomology comparison carries the same complex
difference to the actual countable cohomology difference, preserving every map. -/
@[reassoc]
theorem dualResolutionFiniteQuotientProductHomologyIso_difference (p n : ℤ) :
    HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientRoosDifference p) n ≫
        (K.dualResolutionFiniteQuotientProductHomologyIso p n).hom =
      (K.dualResolutionFiniteQuotientProductHomologyIso p n).hom ≫
        K.dualResolutionFiniteQuotientCohomologyDifference p n := by
  apply Pi.hom_ext
  intro k
  simp only [Category.assoc, dualResolutionFiniteQuotientProductHomologyIso_projection,
    dualResolutionFiniteQuotientCohomologyDifference, comp_sub, sub_comp,
    Category.comp_id, Pi.lift_π, Pi.lift_π_assoc]
  rw [← HomologicalComplex.homologyMap_comp,
    dualResolutionFiniteQuotientRoosDifference_projection,
    HomologicalComplex.homologyMap_sub, HomologicalComplex.homologyMap_comp]

/-- The actual previous-difference cokernel is transported to the
countable cohomology obstruction by the same exact-product comparison. -/
def dualResolutionFiniteQuotientCohomologyObstructionIso (p n : ℤ) :
    cokernel (HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientRoosDifference p) n) ≅
      cokernel (K.dualResolutionFiniteQuotientCohomologyDifference p n) :=
  cokernel.mapIso _ _
    (K.dualResolutionFiniteQuotientProductHomologyIso p n)
    (K.dualResolutionFiniteQuotientProductHomologyIso p n)
    (K.dualResolutionFiniteQuotientProductHomologyIso_difference p n)

/-- The actual current-difference kernel is transported to the
countable cohomology kernel by the same original projection comparison. -/
def dualResolutionFiniteQuotientCohomologyKernelIso (p n : ℤ) :
    kernel (HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientRoosDifference p) n) ≅
      kernel (K.dualResolutionFiniteQuotientCohomologyDifference p n) :=
  kernel.mapIso _ _
    (K.dualResolutionFiniteQuotientProductHomologyIso p n)
    (K.dualResolutionFiniteQuotientProductHomologyIso p n)
    (K.dualResolutionFiniteQuotientProductHomologyIso_difference p n)

@[reassoc]
theorem dualResolutionFiniteQuotientCohomologyObstructionIso_π (p n : ℤ) :
    cokernel.π (HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientRoosDifference p) n) ≫
        (K.dualResolutionFiniteQuotientCohomologyObstructionIso p n).hom =
      (K.dualResolutionFiniteQuotientProductHomologyIso p n).hom ≫
        cokernel.π (K.dualResolutionFiniteQuotientCohomologyDifference p n) := by
  simp only [dualResolutionFiniteQuotientCohomologyObstructionIso,
    cokernel.mapIso_hom, cokernel.map, cokernel.π_desc]

@[reassoc]
theorem dualResolutionFiniteQuotientCohomologyKernelIso_ι (p n : ℤ) :
    (K.dualResolutionFiniteQuotientCohomologyKernelIso p n).hom ≫
        kernel.ι (K.dualResolutionFiniteQuotientCohomologyDifference p n) =
      kernel.ι (HomologicalComplex.homologyMap (K.dualResolutionFiniteQuotientRoosDifference p) n) ≫
        (K.dualResolutionFiniteQuotientProductHomologyIso p n).hom := by
  simp only [dualResolutionFiniteQuotientCohomologyKernelIso,
    kernel.mapIso_hom, kernel.map, kernel.lift_ι]

/-- The actual Milnor sequence with countable cohomology obstruction
and kernel endpoints, transported from the physical short exact sequence. -/
def dualResolutionFiniteQuotientCohomologyMilnorShortComplex (p n : ℤ) :
    CategoryTheory.ShortComplex D := by
  let S := K.dualResolutionFiniteQuotientMilnorShortComplex p n
  let e₀ := K.dualResolutionFiniteQuotientCohomologyObstructionIso p (n - 1)
  let e₁ := K.dualResolutionFiniteQuotientCohomologyKernelIso p n
  exact CategoryTheory.ShortComplex.mk (e₀.inv ≫ S.f) (S.g ≫ e₁.hom) (by
    simp only [Category.assoc, S.zero_assoc, comp_zero])

/-- The actual countable cohomology Milnor sequence is short exact.
Its computed obstruction is retained; weak grading requires the separate
actual image/obstruction comparison. -/
theorem dualResolutionFiniteQuotientCohomologyMilnorShortComplex_shortExact (p n : ℤ) :
    (K.dualResolutionFiniteQuotientCohomologyMilnorShortComplex p n).ShortExact := by
  let S := K.dualResolutionFiniteQuotientMilnorShortComplex p n
  let e₀ := K.dualResolutionFiniteQuotientCohomologyObstructionIso p (n - 1)
  let e₁ := K.dualResolutionFiniteQuotientCohomologyKernelIso p n
  let e : S ≅ K.dualResolutionFiniteQuotientCohomologyMilnorShortComplex p n :=
    CategoryTheory.ShortComplex.isoMk e₀ (Iso.refl _) e₁
      (by simp only [dualResolutionFiniteQuotientCohomologyMilnorShortComplex,
        Iso.refl_hom, Category.comp_id, ← Category.assoc, Iso.hom_inv_id_assoc])
      (by simp only [dualResolutionFiniteQuotientCohomologyMilnorShortComplex,
        Iso.refl_hom, Category.id_comp])
  exact CategoryTheory.ShortComplex.shortExact_of_iso e
    (K.dualResolutionFiniteQuotientMilnorShortComplex_shortExact p n)

/-- The actual inverse tower of cohomology of the original finite
physical quotients, with all original transition maps. -/
def dualResolutionFiniteQuotientCohomologyTower (p n : ℤ) : ℕᵒᵖ ⥤ D :=
  K.dualResolutionFiniteQuotientTower p ⋙
    HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n

/-- The kernel of the actual countable cohomology difference supplies
its original coordinate cone, without assuming inverse-limit exactness. -/
def dualResolutionFiniteQuotientCohomologyKernelCone (p n : ℤ) :
    Cone (K.dualResolutionFiniteQuotientCohomologyTower p n) where
  pt := kernel (K.dualResolutionFiniteQuotientCohomologyDifference p n)
  π := CategoryTheory.NatTrans.ofOpSequence
    (fun k => kernel.ι (K.dualResolutionFiniteQuotientCohomologyDifference p n) ≫
      Pi.π (fun j : ℕ =>
        (K.dualResolutionFiniteTailQuotient p (1 + (j : ℤ)) (by omega)).homology n) k)
    (fun k => by
      have hh := congrArg (fun f => f ≫ Pi.π (fun j : ℕ =>
        (K.dualResolutionFiniteTailQuotient p (1 + (j : ℤ)) (by omega)).homology n) k)
        (kernel.condition (K.dualResolutionFiniteQuotientCohomologyDifference p n))
      simp only [dualResolutionFiniteQuotientCohomologyDifference, comp_sub,
        Category.comp_id, sub_comp, Category.assoc, Pi.lift_π,
        Pi.lift_π_assoc, zero_comp] at hh
      exact (sub_eq_zero.mp hh).symm)

/-- The actual cohomology difference kernel is a genuine limit of
the cohomology tower, by product and kernel universal properties only. -/
def dualResolutionFiniteQuotientCohomologyKernelConeIsLimit (p n : ℤ) :
    IsLimit (K.dualResolutionFiniteQuotientCohomologyKernelCone p n) := by
  let B := K.dualResolutionFiniteQuotientCohomologyDifference p n
  let Q := fun j : ℕ =>
    (K.dualResolutionFiniteTailQuotient p (1 + (j : ℤ)) (by omega)).homology n
  let lift (s : Cone (K.dualResolutionFiniteQuotientCohomologyTower p n)) :
      s.pt ⟶ kernel B := by
    let x := Pi.lift (fun j => s.π.app (Opposite.op j))
    have hx : x ≫ B = 0 := by
      apply Pi.hom_ext
      intro k
      simp only [B, dualResolutionFiniteQuotientCohomologyDifference,
        comp_sub, Category.comp_id, sub_comp, x, Category.assoc,
        Pi.lift_π, Pi.lift_π_assoc, zero_comp]
      rw [← s.w (homOfLE (Nat.le_succ k)).op]
      exact sub_self _
    exact kernel.lift B x hx
  refine { lift := lift, fac := ?_, uniq := ?_ }
  · intro s j
    cases j with
    | op k =>
        simp only [lift, dualResolutionFiniteQuotientCohomologyKernelCone,
          Category.assoc, kernel.lift_ι_assoc, Pi.lift_π]
  · intro s f hf
    apply (cancel_mono (kernel.ι B)).1
    apply Pi.hom_ext
    intro k
    have hh := hf (Opposite.op k)
    simpa only [lift, dualResolutionFiniteQuotientCohomologyKernelCone,
      Category.assoc, kernel.lift_ι_assoc, Pi.lift_π] using hh

/-- Existence of the actual cohomology tower limit follows from its
constructed product-kernel cone, not a convergence or comparison premise. -/
theorem dualResolutionFiniteQuotientCohomologyTower_hasLimit (p n : ℤ) :
    HasLimit (K.dualResolutionFiniteQuotientCohomologyTower p n) :=
  ⟨⟨⟨_, K.dualResolutionFiniteQuotientCohomologyKernelConeIsLimit p n⟩⟩⟩

/-- The actual cohomology difference kernel agrees with the chosen
limit of that same cohomology tower, with the original cone retained. -/
def dualResolutionFiniteQuotientCohomologyKernelLimitIso (p n : ℤ) :
    letI := K.dualResolutionFiniteQuotientCohomologyTower_hasLimit p n
    kernel (K.dualResolutionFiniteQuotientCohomologyDifference p n) ≅
      limit (K.dualResolutionFiniteQuotientCohomologyTower p n) := by
  letI := K.dualResolutionFiniteQuotientCohomologyTower_hasLimit p n
  exact (K.dualResolutionFiniteQuotientCohomologyKernelConeIsLimit p n).conePointUniqueUpToIso
    (limit.isLimit (K.dualResolutionFiniteQuotientCohomologyTower p n))

@[reassoc]
theorem dualResolutionFiniteQuotientCohomologyKernelLimitIso_projection
    (p n : ℤ) (k : ℕ) :
    letI := K.dualResolutionFiniteQuotientCohomologyTower_hasLimit p n
    (K.dualResolutionFiniteQuotientCohomologyKernelLimitIso p n).hom ≫
        limit.π (K.dualResolutionFiniteQuotientCohomologyTower p n) (Opposite.op k) =
      kernel.ι (K.dualResolutionFiniteQuotientCohomologyDifference p n) ≫
        Pi.π (fun j : ℕ =>
          (K.dualResolutionFiniteTailQuotient p (1 + (j : ℤ)) (by omega)).homology n) k :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Opposite.op k)

/-- The computed Milnor epimorphism to the actual cohomology tower
limit, retaining its computed preceding obstruction. -/
def dualResolutionFiniteQuotientMilnorLimitMap (p n : ℤ) :
    letI := K.dualResolutionFiniteQuotientCohomologyTower_hasLimit p n
    (K.dualResolutionTail p).homology n ⟶
      limit (K.dualResolutionFiniteQuotientCohomologyTower p n) := by
  letI := K.dualResolutionFiniteQuotientCohomologyTower_hasLimit p n
  exact (K.dualResolutionFiniteQuotientCohomologyMilnorShortComplex p n).g ≫
    (K.dualResolutionFiniteQuotientCohomologyKernelLimitIso p n).hom

/-- The computed Milnor map recovers every original physical quotient
map on cohomology. -/
@[reassoc]
theorem dualResolutionFiniteQuotientMilnorLimitMap_projection (p n : ℤ) (k : ℕ) :
    letI := K.dualResolutionFiniteQuotientCohomologyTower_hasLimit p n
    K.dualResolutionFiniteQuotientMilnorLimitMap p n ≫
        limit.π (K.dualResolutionFiniteQuotientCohomologyTower p n) (Opposite.op k) =
      HomologicalComplex.homologyMap
        ((K.dualResolutionFiniteQuotientCone p).π.app (Opposite.op k)) n := by
  letI := K.dualResolutionFiniteQuotientCohomologyTower_hasLimit p n
  dsimp only [dualResolutionFiniteQuotientMilnorLimitMap,
    dualResolutionFiniteQuotientCohomologyMilnorShortComplex]
  rw [Category.assoc, dualResolutionFiniteQuotientCohomologyKernelLimitIso_projection,
    ← Category.assoc, dualResolutionFiniteQuotientCohomologyKernelIso_ι,
    Category.assoc, dualResolutionFiniteQuotientProductHomologyIso_projection]
  dsimp only [dualResolutionFiniteQuotientMilnorShortComplex]
  rw [← Category.assoc, kernel.lift_ι, ← HomologicalComplex.homologyMap_comp]
  simp only [dualResolutionFiniteQuotientRoosInclusion, Pi.lift_π]

/-- The canonical cohomology comparison is formed from the actual
original quotient cone, without assuming that homology preserves inverse limits. -/
def dualResolutionFiniteQuotientCohomologyLimitComparison (p n : ℤ) :
    letI := K.dualResolutionFiniteQuotientCohomologyTower_hasLimit p n
    (K.dualResolutionTail p).homology n ⟶
      limit (K.dualResolutionFiniteQuotientCohomologyTower p n) := by
  letI := K.dualResolutionFiniteQuotientCohomologyTower_hasLimit p n
  exact limit.lift (K.dualResolutionFiniteQuotientCohomologyTower p n)
    ((HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n).mapCone
      (K.dualResolutionFiniteQuotientCone p))

/-- The actual quotient-cone comparison is the computed Milnor map;
the equality is proved with all original limit projections. -/
theorem dualResolutionFiniteQuotientCohomologyLimitComparison_eq_milnor (p n : ℤ) :
    K.dualResolutionFiniteQuotientCohomologyLimitComparison p n =
      K.dualResolutionFiniteQuotientMilnorLimitMap p n := by
  letI := K.dualResolutionFiniteQuotientCohomologyTower_hasLimit p n
  apply limit.hom_ext
  intro j
  cases j with
  | op k =>
      dsimp only [dualResolutionFiniteQuotientCohomologyLimitComparison]
      rw [limit.lift_π, dualResolutionFiniteQuotientMilnorLimitMap_projection]
      rfl

/-- Under exact countable TARGET products, the actual canonical
cohomology comparison is epic by the constructed Milnor sequence. This
retains its kernel obstruction and does not assert weak graded convergence. -/
theorem dualResolutionFiniteQuotientCohomologyLimitComparison_epi (p n : ℤ) :
    Epi (K.dualResolutionFiniteQuotientCohomologyLimitComparison p n) := by
  rw [dualResolutionFiniteQuotientCohomologyLimitComparison_eq_milnor]
  letI := (K.dualResolutionFiniteQuotientCohomologyMilnorShortComplex_shortExact p n).epi_g
  dsimp only [dualResolutionFiniteQuotientMilnorLimitMap]
  infer_instance

/-- The actual Milnor short complex with the chosen inverse
cohomology limit as its endpoint and the original canonical comparison. -/
def dualResolutionFiniteQuotientMilnorLimitShortComplex (p n : ℤ) :
    CategoryTheory.ShortComplex D := by
  letI := K.dualResolutionFiniteQuotientCohomologyTower_hasLimit p n
  let S := K.dualResolutionFiniteQuotientCohomologyMilnorShortComplex p n
  exact CategoryTheory.ShortComplex.mk S.f
    (K.dualResolutionFiniteQuotientCohomologyLimitComparison p n) (by
      rw [dualResolutionFiniteQuotientCohomologyLimitComparison_eq_milnor]
      dsimp only [dualResolutionFiniteQuotientMilnorLimitMap]
      rw [← Category.assoc, S.zero, zero_comp])

/-- The actual canonical inverse-cohomology comparison has the
computed Milnor obstruction as its kernel. -/
theorem dualResolutionFiniteQuotientMilnorLimitShortComplex_shortExact (p n : ℤ) :
    (K.dualResolutionFiniteQuotientMilnorLimitShortComplex p n).ShortExact := by
  letI := K.dualResolutionFiniteQuotientCohomologyTower_hasLimit p n
  let S := K.dualResolutionFiniteQuotientCohomologyMilnorShortComplex p n
  let e := K.dualResolutionFiniteQuotientCohomologyKernelLimitIso p n
  let iso : S ≅ K.dualResolutionFiniteQuotientMilnorLimitShortComplex p n :=
    CategoryTheory.ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e
      (by simp only [dualResolutionFiniteQuotientMilnorLimitShortComplex,
        Iso.refl_hom, Category.id_comp, Category.comp_id])
      (by rw [dualResolutionFiniteQuotientCohomologyLimitComparison_eq_milnor]
          simp only [dualResolutionFiniteQuotientMilnorLimitShortComplex,
            dualResolutionFiniteQuotientMilnorLimitMap, Iso.refl_hom, Category.id_comp])
  exact CategoryTheory.ShortComplex.shortExact_of_iso iso
    (K.dualResolutionFiniteQuotientCohomologyMilnorShortComplex_shortExact p n)

/-- The obstruction identifies with the actual kernel of the
canonical chosen-total-to-inverse-cohomology comparison. -/
def dualResolutionFiniteQuotientMilnorObstructionKernelIso (p n : ℤ) :
    cokernel (K.dualResolutionFiniteQuotientCohomologyDifference p (n - 1)) ≅
      kernel (K.dualResolutionFiniteQuotientCohomologyLimitComparison p n) :=
  (K.dualResolutionFiniteQuotientMilnorLimitShortComplex_shortExact p n).fIsKernel.conePointUniqueUpToIso
    (kernelIsKernel (K.dualResolutionFiniteQuotientCohomologyLimitComparison p n))

@[reassoc]
theorem dualResolutionFiniteQuotientMilnorObstructionKernelIso_ι (p n : ℤ) :
    (K.dualResolutionFiniteQuotientMilnorObstructionKernelIso p n).hom ≫
        kernel.ι (K.dualResolutionFiniteQuotientCohomologyLimitComparison p n) =
      (K.dualResolutionFiniteQuotientMilnorLimitShortComplex p n).f :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

/-- The actual first-layer connecting map followed by the actual
canonical inverse-cohomology comparison of the later tail. -/
def dualResolutionTailFirstLayerInverseConnecting (p n : ℤ) :
    letI := K.dualResolutionFiniteQuotientCohomologyTower_hasLimit (p + 1) (n + 1)
    (cokernel (K.dualResolutionTailMap p (p + 1) (by omega))).homology n ⟶
      limit (K.dualResolutionFiniteQuotientCohomologyTower (p + 1) (n + 1)) :=
  K.dualResolutionTailFirstLayerConnecting p n ≫
    K.dualResolutionFiniteQuotientCohomologyLimitComparison (p + 1) (n + 1)

/-- The actual inverse first-layer connecting map vanishes on a
morphism exactly when all original finite higher-tail quotient tests
vanish. This is a limit-projection criterion, not an image-lift assumption. -/
theorem dualResolutionTailFirstLayerInverseConnecting_comp_eq_zero_iff
    (p n : ℤ) {A : D}
    (x : A ⟶ (cokernel (K.dualResolutionTailMap p (p + 1) (by omega))).homology n) :
    x ≫ K.dualResolutionTailFirstLayerInverseConnecting p n = 0 ↔
      ∀ k : ℕ, x ≫ K.dualResolutionTailFirstLayerConnecting p n ≫
        HomologicalComplex.homologyMap
          ((K.dualResolutionFiniteQuotientCone (p + 1)).π.app (Opposite.op k)) (n + 1) = 0 := by
  letI := K.dualResolutionFiniteQuotientCohomologyTower_hasLimit (p + 1) (n + 1)
  constructor
  · intro hx k
    have h := congrArg (fun f => f ≫
      limit.π (K.dualResolutionFiniteQuotientCohomologyTower (p + 1) (n + 1)) (Opposite.op k)) hx
    simpa only [dualResolutionTailFirstLayerInverseConnecting, Category.assoc,
      dualResolutionFiniteQuotientCohomologyLimitComparison_eq_milnor,
      dualResolutionFiniteQuotientMilnorLimitMap_projection, zero_comp] using h
  · intro hx
    apply limit.hom_ext
    intro j
    cases j with
    | op k =>
        simpa only [dualResolutionTailFirstLayerInverseConnecting, Category.assoc,
          dualResolutionFiniteQuotientCohomologyLimitComparison_eq_milnor,
          dualResolutionFiniteQuotientMilnorLimitMap_projection, zero_comp] using hx k

/-- The actual inverse-cycle kernel maps into the actual kernel of
the later-tail Milnor comparison through its original connecting map. -/
def dualResolutionTailFirstLayerInverseCycleToMilnorKernel (p n : ℤ) :
    kernel (K.dualResolutionTailFirstLayerInverseConnecting p n) ⟶
      kernel (K.dualResolutionFiniteQuotientCohomologyLimitComparison (p + 1) (n + 1)) :=
  kernel.lift (K.dualResolutionFiniteQuotientCohomologyLimitComparison (p + 1) (n + 1))
    (kernel.ι (K.dualResolutionTailFirstLayerInverseConnecting p n) ≫
      K.dualResolutionTailFirstLayerConnecting p n) (by
        rw [Category.assoc]
        exact kernel.condition (K.dualResolutionTailFirstLayerInverseConnecting p n))

/-- The remaining inverse first-layer image obstruction is mapped
into the actual computed later-tail Milnor cokernel. It is not set to zero. -/
def dualResolutionTailFirstLayerInverseCycleObstruction (p n : ℤ) :
    kernel (K.dualResolutionTailFirstLayerInverseConnecting p n) ⟶
      cokernel (K.dualResolutionFiniteQuotientCohomologyDifference (p + 1) n) :=
  K.dualResolutionTailFirstLayerInverseCycleToMilnorKernel p n ≫
    (K.dualResolutionFiniteQuotientMilnorObstructionKernelIso (p + 1) (n + 1)).inv

/-- The actual obstruction map retains the original physical
first-layer connecting map after inclusion into later-tail cohomology. -/
@[reassoc]
theorem dualResolutionTailFirstLayerInverseCycleObstruction_inclusion (p n : ℤ) :
    K.dualResolutionTailFirstLayerInverseCycleObstruction p n ≫
        (K.dualResolutionFiniteQuotientMilnorLimitShortComplex (p + 1) (n + 1)).f =
      kernel.ι (K.dualResolutionTailFirstLayerInverseConnecting p n) ≫
        K.dualResolutionTailFirstLayerConnecting p n := by
  rw [← K.dualResolutionFiniteQuotientMilnorObstructionKernelIso_ι (p + 1) (n + 1)]
  dsimp only [dualResolutionTailFirstLayerInverseCycleObstruction]
  rw [Category.assoc, ← Category.assoc,
    Iso.inv_hom_id_assoc]
  simp only [dualResolutionTailFirstLayerInverseCycleToMilnorKernel, kernel.lift_ι]

/-- The actual kernel-cokernel obstruction sequence of the original
physical connecting map and its canonical inverse-cohomology comparison.
Its first three objects are actual physical cycles, inverse cycles and
the actual later-tail Milnor kernel. -/
def dualResolutionTailFirstLayerImageObstructionSequence (p n : ℤ) :
    CategoryTheory.ComposableArrows D 5 :=
  CategoryTheory.kernelCokernelCompSequence
    (K.dualResolutionTailFirstLayerConnecting p n)
    (K.dualResolutionFiniteQuotientCohomologyLimitComparison (p + 1) (n + 1))

/-- The actual image-obstruction sequence is exact by the native
kernel-cokernel composition theorem; no obstruction term is collapsed. -/
theorem dualResolutionTailFirstLayerImageObstructionSequence_exact (p n : ℤ) :
    (K.dualResolutionTailFirstLayerImageObstructionSequence p n).Exact :=
  CategoryTheory.kernelCokernelCompSequence_exact _ _

/-- The actual inverse-cycle-to-Milnor-kernel map is the original
middle map of that exact image-obstruction sequence. -/
theorem dualResolutionTailFirstLayerImageObstructionSequence_middle (p n : ℤ) :
    (K.dualResolutionTailFirstLayerImageObstructionSequence p n).map' 1 2 =
      K.dualResolutionTailFirstLayerInverseCycleToMilnorKernel p n := by
  simp only [dualResolutionTailFirstLayerImageObstructionSequence,
    CategoryTheory.kernelCokernelCompSequence, dualResolutionTailFirstLayerInverseCycleToMilnorKernel,
    kernel.map, Category.id_comp, Category.comp_id]

end ExactCountableProducts

end CountableProducts

/-- The actual spectral-object composite-interval cohomology image is
the genuine cycle kernel by native spectral-object exactness. This is the
finite-cycle model used to identify the same-S1 initial-page cycle tower. -/
def dualResolutionFiniteIntervalImageCyclesIso (p r n : ℤ) (hr : 1 ≤ r) :
    image ((K.dualResolutionTailSpectralObject.H n).map
      (CategoryTheory.ComposableArrows.twoδ₁Toδ₀
        (homOfLE (show ((-(p + r) : ℤ) : EInt) ≤ ((-(p + 1) : ℤ) : EInt) by simp; omega))
        (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp))
        (homOfLE (show ((-(p + r) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp; omega))
        (Subsingleton.elim _ _))) ≅
      K.dualResolutionTailSpectralObject.cycles
        (homOfLE (show ((-(p + r) : ℤ) : EInt) ≤ ((-(p + 1) : ℤ) : EInt) by simp; omega))
        (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp)) n := by
  let f := homOfLE (show ((-(p + r) : ℤ) : EInt) ≤ ((-(p + 1) : ℤ) : EInt) by simp; omega)
  let g := homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp)
  let fg := homOfLE (show ((-(p + r) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp; omega)
  let S := K.dualResolutionTailSpectralObject.sc₃ f g fg (Subsingleton.elim _ _) n (n + 1) rfl
  have hS : S.Exact := K.dualResolutionTailSpectralObject.exact₃
    f g fg (Subsingleton.elim _ _) n (n + 1) rfl
  letI := hS.isIso_imageToKernel'
  exact asIso (CategoryTheory.imageToKernel' S.f S.g S.zero)

/-- The finite image-to-cycle comparison retains the actual inclusion
into the original first-layer interval cohomology object. -/
@[reassoc]
theorem dualResolutionFiniteIntervalImageCyclesIso_ι (p r n : ℤ) (hr : 1 ≤ r) :
    (K.dualResolutionFiniteIntervalImageCyclesIso p r n hr).hom ≫
        K.dualResolutionTailSpectralObject.iCycles
          (homOfLE (show ((-(p + r) : ℤ) : EInt) ≤ ((-(p + 1) : ℤ) : EInt) by simp; omega))
          (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp)) n =
      image.ι ((K.dualResolutionTailSpectralObject.H n).map
        (CategoryTheory.ComposableArrows.twoδ₁Toδ₀
          (homOfLE (show ((-(p + r) : ℤ) : EInt) ≤ ((-(p + 1) : ℤ) : EInt) by simp; omega))
          (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp))
          (homOfLE (show ((-(p + r) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp; omega))
          (Subsingleton.elim _ _))) := by
  dsimp only [dualResolutionFiniteIntervalImageCyclesIso,
    CategoryTheory.Abelian.SpectralObject.iCycles,
    CategoryTheory.Abelian.SpectralObject.cycles]
  simp only [CategoryTheory.imageToKernel', kernel.lift_ι]

/-- The physical finite-quotient cohomology image identifies with
the actual native finite interval cycle kernel, through the actual map square. -/
def dualResolutionPhysicalFiniteImageCyclesIso (p r n : ℤ) (hr : 1 ≤ r) :
    image (HomologicalComplex.homologyMap
      (K.dualResolutionFiniteQuotientToFirstLayer p r hr) n) ≅
        K.dualResolutionTailSpectralObject.cycles
          (homOfLE (show ((-(p + r) : ℤ) : EInt) ≤ ((-(p + 1) : ℤ) : EInt) by simp <;> omega))
          (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp <;> omega)) n :=
  (K.dualResolutionFiniteQuotientImageIso p r n hr).symm ≪≫
    K.dualResolutionFiniteIntervalImageCyclesIso p r n hr

/-- The physical finite-image/cycle comparison retains the actual
inclusion in cohomology of the physical first-layer quotient. -/
@[reassoc]
theorem dualResolutionPhysicalFiniteImageCyclesIso_inclusion (p r n : ℤ) (hr : 1 ≤ r) :
    (K.dualResolutionPhysicalFiniteImageCyclesIso p r n hr).hom ≫
        K.dualResolutionTailSpectralObject.iCycles
          (homOfLE (show ((-(p + r) : ℤ) : EInt) ≤ ((-(p + 1) : ℤ) : EInt) by simp <;> omega))
          (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp <;> omega)) n ≫
        (K.dualResolutionTailIntervalHomologyIso p (p + 1) n (by omega)).hom =
      image.ι (HomologicalComplex.homologyMap
        (K.dualResolutionFiniteQuotientToFirstLayer p r hr) n) := by
  dsimp only [dualResolutionPhysicalFiniteImageCyclesIso, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, ← Category.assoc
    (K.dualResolutionFiniteIntervalImageCyclesIso p r n hr).hom,
    dualResolutionFiniteIntervalImageCyclesIso_ι,
    ← dualResolutionFiniteQuotientImageIso_ι,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The same actual product-tail S1 sequence has its first recursive
Z-stage equal to its native first-page cycle inclusion subobject. -/
theorem dualResolutionInitialCycleStage_one (p q : ℤ) :
    CategoryTheory.SpectralSequence.initialPageCycleSubobject
        K.dualResolutionTailSpectralSequence (p, q) 1 =
      Subobject.mk (((K.dualResolutionTailSpectralSequence).page 1).iCycles (p, q)) :=
  CategoryTheory.SpectralSequence.initialPageCycleSubobject_one_eq
    K.dualResolutionTailSpectralSequence (p, q)

/-- The same actual product-tail S1 sequence has its first recursive
B-stage equal to the actual first-page homology-kernel inclusion. -/
theorem dualResolutionInitialBoundaryStage_one (p q : ℤ) :
    CategoryTheory.SpectralSequence.initialPageBoundarySubobject
        K.dualResolutionTailSpectralSequence (p, q) 1 =
      Subobject.mk (kernel.ι (((K.dualResolutionTailSpectralSequence).page 1).homologyπ (p, q)) ≫
        ((K.dualResolutionTailSpectralSequence).page 1).iCycles (p, q)) :=
  CategoryTheory.SpectralSequence.initialPageBoundarySubobject_one_eq
    K.dualResolutionTailSpectralSequence (p, q)

/-- The actual native homology data of a general rth page of the same
product-tail S1, with complete predecessor/successor spots and all six
original interval cuts. This supplies the actual next-cycle inclusion. -/
def dualResolutionPageHomologyData (r p q : ℤ) (hr : 1 ≤ r) :
    (((K.dualResolutionTailSpectralSequence).page r hr).sc'
      (p - r, q + r - 1) (p, q) (p + r, q + 1 - r)).HomologyData :=
  K.dualResolutionTailSpectralObject.spectralSequenceHomologyData
    CategoryTheory.Abelian.SpectralObject.coreE₁DecreasingCohomological
    r (r + 1) rfl hr
    (p - r, q + r - 1) (p, q) (p + r, q + 1 - r)
    ((ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).prev_eq' (by
      change (p - r, q + r - 1) + (r, 1 - r) = (p, q)
      ext <;> simp <;> omega))
    ((ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).next_eq' (by
      change (p, q) + (r, 1 - r) = (p + r, q + 1 - r)
      ext <;> simp <;> omega))
    ((-p - (r + 1) : ℤ) : EInt) ((-p - r : ℤ) : EInt)
    ((-p - 1 : ℤ) : EInt) ((-p : ℤ) : EInt)
    ((-p + r - 1 : ℤ) : EInt) ((-p + (r + 1) - 1 : ℤ) : EInt)
    rfl rfl rfl rfl rfl rfl
    (p + q - 1) (p + q) (p + q + 1) rfl (by omega) rfl

/-- The actual page-r cycle object is the native lower-cut homology
data cycle representative, not a chosen page term or stable result. -/
def dualResolutionPageCyclesIso (r p q : ℤ) (hr : 1 ≤ r) :
    ((K.dualResolutionTailSpectralSequence).page r hr).cycles (p, q) ≅
      (K.dualResolutionPageHomologyData r p q hr).left.K :=
  (((K.dualResolutionTailSpectralSequence).page r hr).cyclesIsoSc'
    (p - r, q + r - 1) (p, q) (p + r, q + 1 - r)
    ((ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).prev_eq' (by
      change (p - r, q + r - 1) + (r, 1 - r) = (p, q)
      ext <;> simp <;> omega))
    ((ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).next_eq' (by
      change (p, q) + (r, 1 - r) = (p + r, q + 1 - r)
      ext <;> simp <;> omega))) ≪≫
    (K.dualResolutionPageHomologyData r p q hr).left.cyclesIso

/-- The native general-page cycle comparison retains its actual
inclusion into the same original page-r term. -/
@[reassoc]
theorem dualResolutionPageCyclesIso_inclusion (r p q : ℤ) (hr : 1 ≤ r) :
    (K.dualResolutionPageCyclesIso r p q hr).hom ≫
        (K.dualResolutionPageHomologyData r p q hr).left.i =
      ((K.dualResolutionTailSpectralSequence).page r hr).iCycles (p, q) := by
  rw [Category.assoc,
    CategoryTheory.ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i]
  exact HomologicalComplex.cyclesIsoSc'_hom_iCycles _ _ _ _ _ _

/-- The actual native general-page cycle representative projects to the
same next page through its original homology-data cokernel and next-page
interval comparison. This is the projection used in the r-induction. -/
def dualResolutionPageCycleProjectionViaData (r p q : ℤ) (hr : 1 ≤ r) :
    (K.dualResolutionPageHomologyData r p q hr).left.K ⟶
      ((K.dualResolutionTailSpectralSequence).page (r + 1) (by omega)).X (p, q) :=
  (K.dualResolutionPageHomologyData r p q hr).left.π ≫
    (K.dualResolutionTailSpectralObject.spectralSequencePageXIso
      CategoryTheory.Abelian.SpectralObject.coreE₁DecreasingCohomological
      (r + 1) (by omega) (p, q)
      ((-p - (r + 1) : ℤ) : EInt) ((-p - 1 : ℤ) : EInt) ((-p : ℤ) : EInt)
      ((-p + (r + 1) - 1 : ℤ) : EInt) rfl rfl rfl rfl
      (p + q - 1) (p + q) (p + q + 1) rfl (by omega) rfl).inv

/-- The actual cycle representative projects to the next native page
through its genuine cycle-object iso, homology projection and page step. -/
def dualResolutionPageCycleProjection (r p q : ℤ) (hr : 1 ≤ r) :
    (K.dualResolutionPageHomologyData r p q hr).left.K ⟶
      ((K.dualResolutionTailSpectralSequence).page (r + 1) (by omega)).X (p, q) :=
  (K.dualResolutionPageCyclesIso r p q hr).inv ≫
    ((K.dualResolutionTailSpectralSequence).page r hr).homologyπ (p, q) ≫
    ((K.dualResolutionTailSpectralSequence).iso r (r + 1) (p, q) rfl hr).hom

/-- The native general-page cycle comparison preserves the actual
homology projection followed by the same native page-step isomorphism. -/
@[reassoc]
theorem dualResolutionPageCyclesIso_projection (r p q : ℤ) (hr : 1 ≤ r) :
    (K.dualResolutionPageCyclesIso r p q hr).hom ≫
        K.dualResolutionPageCycleProjection r p q hr =
      ((K.dualResolutionTailSpectralSequence).page r hr).homologyπ (p, q) ≫
        ((K.dualResolutionTailSpectralSequence).iso r (r + 1) (p, q) rfl hr).hom := by
  dsimp only [dualResolutionPageCycleProjection]
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- The original homology-data/πE projection and the actual native
cycle-to-next-page projection are equal. This retains the precise map
needed to identify the recursive start-page Z/B stages. -/
theorem dualResolutionPageCycleProjectionViaData_eq (r p q : ℤ) (hr : 1 ≤ r) :
    K.dualResolutionPageCycleProjectionViaData r p q hr =
      K.dualResolutionPageCycleProjection r p q hr := by
  apply (cancel_epi (K.dualResolutionPageCyclesIso r p q hr).hom).1
  rw [dualResolutionPageCyclesIso_projection]
  dsimp only [dualResolutionPageCyclesIso, dualResolutionPageCycleProjectionViaData,
    Iso.trans_hom]
  rw [Category.assoc,
    ← CategoryTheory.ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom]
  rw [K.dualResolutionTailSpectralObject.spectralSequence_iso
    CategoryTheory.Abelian.SpectralObject.coreE₁DecreasingCohomological
    r (r + 1) rfl hr
    (p - r, q + r - 1) (p, q) (p + r, q + 1 - r)
    ((ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).prev_eq' (by
      change (p - r, q + r - 1) + (r, 1 - r) = (p, q)
      ext <;> simp <;> omega))
    ((ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).next_eq' (by
      change (p, q) + (r, 1 - r) = (p + r, q + 1 - r)
      ext <;> simp <;> omega))
    ((-p - (r + 1) : ℤ) : EInt) ((-p - r : ℤ) : EInt)
    ((-p - 1 : ℤ) : EInt) ((-p : ℤ) : EInt)
    ((-p + r - 1 : ℤ) : EInt) ((-p + (r + 1) - 1 : ℤ) : EInt)
    rfl rfl rfl rfl rfl rfl (p + q - 1) (p + q) (p + q + 1) rfl (by omega) rfl]
  simp only [Iso.trans_hom, Category.assoc]
  rw [HomologicalComplex.π_homologyIsoSc'_hom]

/-- The actual successor-stage object expressed with the native
general-page cycle representative and the original prior-stage projection. -/
def dualResolutionNativeSuccessorStage (p q : ℤ) (k : ℕ) : D :=
  pullback
    (CategoryTheory.SpectralSequence.initialPageStage K.dualResolutionTailSpectralSequence (p, q) k).proj
    (K.dualResolutionPageHomologyData (1 + (k : ℤ)) p q (by omega)).left.i

/-- The actual recursive successor stage agrees with the pullback using
the native general-page cycle representative; both pullback coordinates
are retained, rather than replacing the start-stage object by a page term. -/
def dualResolutionRecursiveSuccessorStageIso (p q : ℤ) (k : ℕ) :
    (CategoryTheory.SpectralSequence.initialPageStage
      K.dualResolutionTailSpectralSequence (p, q) (k + 1)).obj ≅
        K.dualResolutionNativeSuccessorStage p q k := by
  let s := CategoryTheory.SpectralSequence.initialPageStage
    K.dualResolutionTailSpectralSequence (p, q) k
  let e := K.dualResolutionPageCyclesIso (1 + (k : ℤ)) p q (by omega)
  let i := (K.dualResolutionPageHomologyData (1 + (k : ℤ)) p q (by omega)).left.i
  have he : e.hom ≫ i =
      ((K.dualResolutionTailSpectralSequence).page (1 + (k : ℤ)) (by omega)).iCycles (p, q) :=
    K.dualResolutionPageCyclesIso_inclusion _ _ _ _
  change pullback s.proj
      (((K.dualResolutionTailSpectralSequence).page (1 + (k : ℤ)) (by omega)).iCycles (p, q)) ≅
    pullback s.proj i
  refine
    { hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ e.hom) (by
        rw [Category.assoc, he, pullback.condition])
      inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ e.inv) (by
        rw [← he]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        exact pullback.condition)
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.comp_id]
    · simp only [Category.assoc, pullback.lift_snd, Iso.hom_inv_id_assoc, Category.comp_id]
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.comp_id]
    · simp only [Category.assoc, pullback.lift_snd, Iso.inv_hom_id_assoc, Category.comp_id]

/-- Inclusion of the actual native successor pullback into the original
start-page term uses the same prior-stage inclusion. -/
def dualResolutionNativeSuccessorStageInclusion (p q : ℤ) (k : ℕ) :
    K.dualResolutionNativeSuccessorStage p q k ⟶
      ((K.dualResolutionTailSpectralSequence).page 1 le_rfl).X (p, q) :=
  pullback.fst _ _ ≫
    (CategoryTheory.SpectralSequence.initialPageStage K.dualResolutionTailSpectralSequence (p, q) k).incl

/-- Projection of the actual native successor pullback uses the actual
cycle representative's native next-page projection. -/
def dualResolutionNativeSuccessorStageProjection (p q : ℤ) (k : ℕ) :
    K.dualResolutionNativeSuccessorStage p q k ⟶
      ((K.dualResolutionTailSpectralSequence).page (1 + ((k + 1 : ℕ) : ℤ)) (by omega)).X (p, q) :=
  pullback.snd _ _ ≫
    K.dualResolutionPageCycleProjection (1 + (k : ℤ)) p q (by omega) ≫
    ((K.dualResolutionTailSpectralSequence).pageXIsoOfEq (p, q)
      ((1 + (k : ℤ)) + 1) (1 + ((k + 1 : ℕ) : ℤ)) (by omega) (by omega)).hom

/-- The general recursive/native successor-stage iso retains the actual
inclusion into the same start-page object. -/
@[reassoc]
theorem dualResolutionRecursiveSuccessorStageIso_inclusion (p q : ℤ) (k : ℕ) :
    (K.dualResolutionRecursiveSuccessorStageIso p q k).hom ≫
        K.dualResolutionNativeSuccessorStageInclusion p q k =
      (CategoryTheory.SpectralSequence.initialPageStage
        K.dualResolutionTailSpectralSequence (p, q) (k + 1)).incl := by
  dsimp only [dualResolutionRecursiveSuccessorStageIso, dualResolutionNativeSuccessorStageInclusion]
  rw [← Category.assoc, pullback.lift_fst]
  rfl

/-- The general recursive/native successor-stage iso retains the actual
projection to the same next page through the native cycle/πE compatibility. -/
@[reassoc]
theorem dualResolutionRecursiveSuccessorStageIso_projection (p q : ℤ) (k : ℕ) :
    (K.dualResolutionRecursiveSuccessorStageIso p q k).hom ≫
        K.dualResolutionNativeSuccessorStageProjection p q k =
      (CategoryTheory.SpectralSequence.initialPageStage
        K.dualResolutionTailSpectralSequence (p, q) (k + 1)).proj := by
  dsimp only [dualResolutionRecursiveSuccessorStageIso, dualResolutionNativeSuccessorStageProjection]
  rw [← Category.assoc, pullback.lift_snd, Category.assoc,
    dualResolutionPageCyclesIso_projection]
  dsimp only [CategoryTheory.SpectralSequence.initialPageStage]
  congr 2
  simp only [CategoryTheory.SpectralSequence.pageXIsoOfEq]

/-- The actual native successor-stage inclusion is monic by the original
recursive inclusion and the actual stage isomorphism. -/
instance dualResolutionNativeSuccessorStageInclusion_mono (p q : ℤ) (k : ℕ) :
    Mono (K.dualResolutionNativeSuccessorStageInclusion p q k) := by
  letI := (CategoryTheory.SpectralSequence.initialPageStage
    K.dualResolutionTailSpectralSequence (p, q) (k + 1)).mono_incl
  exact mono_of_mono_fac (K.dualResolutionRecursiveSuccessorStageIso_inclusion p q k)

/-- The actual recursive Z-stage subobject is exactly the native cycle
pullback-stage inclusion subobject at every page offset. -/
theorem dualResolutionInitialCycleStage_succ_eq_native (p q : ℤ) (k : ℕ) :
    CategoryTheory.SpectralSequence.initialPageCycleSubobject
        K.dualResolutionTailSpectralSequence (p, q) (k + 1) =
      Subobject.mk (K.dualResolutionNativeSuccessorStageInclusion p q k) := by
  letI := (CategoryTheory.SpectralSequence.initialPageStage
    K.dualResolutionTailSpectralSequence (p, q) (k + 1)).mono_incl
  exact Subobject.mk_eq_mk_of_comm _ _ (K.dualResolutionRecursiveSuccessorStageIso p q k)
    (K.dualResolutionRecursiveSuccessorStageIso_inclusion p q k)

/-- The corresponding recursive B-stage kernel is transported by the
same actual stage iso and original equal page projections. -/
def dualResolutionRecursiveSuccessorBoundaryKernelIso (p q : ℤ) (k : ℕ) :
    kernel (CategoryTheory.SpectralSequence.initialPageStage
      K.dualResolutionTailSpectralSequence (p, q) (k + 1)).proj ≅
        kernel (K.dualResolutionNativeSuccessorStageProjection p q k) :=
  kernel.mapIso
    (CategoryTheory.SpectralSequence.initialPageStage
      K.dualResolutionTailSpectralSequence (p, q) (k + 1)).proj
    (K.dualResolutionNativeSuccessorStageProjection p q k)
    (K.dualResolutionRecursiveSuccessorStageIso p q k) (Iso.refl _) (by
      rw [Iso.refl_hom, Category.comp_id]
      exact (K.dualResolutionRecursiveSuccessorStageIso_projection p q k).symm)

/-- The actual recursive B-stage inclusion equals the native successor
projection-kernel inclusion in the same start page, for every offset. -/
theorem dualResolutionInitialBoundaryStage_succ_eq_native (p q : ℤ) (k : ℕ) :
    CategoryTheory.SpectralSequence.initialPageBoundarySubobject
        K.dualResolutionTailSpectralSequence (p, q) (k + 1) =
      Subobject.mk (kernel.ι (K.dualResolutionNativeSuccessorStageProjection p q k) ≫
        K.dualResolutionNativeSuccessorStageInclusion p q k) := by
  letI := (CategoryTheory.SpectralSequence.initialPageStage
    K.dualResolutionTailSpectralSequence (p, q) (k + 1)).mono_incl
  apply Subobject.mk_eq_mk_of_comm _ _ (K.dualResolutionRecursiveSuccessorBoundaryKernelIso p q k)
  dsimp only [dualResolutionRecursiveSuccessorBoundaryKernelIso, kernel.mapIso, kernel.map]
  rw [← Category.assoc, kernel.lift_ι, Category.assoc,
    dualResolutionRecursiveSuccessorStageIso_inclusion]

/-- The nonrecursive finite cycle model at page `1+k`. Its inclusion
is the actual interval kernel inclusion in the first page, and its
projection is the native `πE` map to that same page `1+k`. -/
def dualResolutionFiniteCycleStage (p q : ℤ) (k : ℕ) :
    CategoryTheory.SpectralSequence.InitialPageStage
      K.dualResolutionTailSpectralSequence (p, q) k := by
  let X := K.dualResolutionTailSpectralObject
  let r := 1 + (k : ℤ)
  let f := homOfLE (show ((-p - 1 - (k : ℤ) : ℤ) : EInt) ≤
    ((-p - 1 : ℤ) : EInt) by simp <;> omega)
  let g := homOfLE (show ((-p - 1 : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp)
  let h := homOfLE (show ((-p : ℤ) : EInt) ≤
    ((-p + (k : ℤ) : ℤ) : EInt) by simp)
  let e₁ := X.spectralSequenceFirstPageXIso
    CategoryTheory.Abelian.SpectralObject.coreE₁DecreasingCohomological
    (p, q) ((-p - 1 : ℤ) : EInt) ((-p : ℤ) : EInt) rfl rfl (p + q) rfl
  let eᵣ := X.spectralSequencePageXIso
    CategoryTheory.Abelian.SpectralObject.coreE₁DecreasingCohomological
    r (by omega) (p, q)
    ((-p - 1 - (k : ℤ) : ℤ) : EInt) ((-p - 1 : ℤ) : EInt)
    ((-p : ℤ) : EInt) ((-p + (k : ℤ) : ℤ) : EInt)
    (by congr 1 <;> omega) rfl rfl (by congr 1 <;> omega)
    (p + q - 1) (p + q) (p + q + 1) rfl (by omega) rfl
  exact
    { obj := X.cycles f g (p + q)
      incl := X.iCycles f g (p + q) ≫ e₁.inv
      mono_incl := by infer_instance
      proj := X.πE f g h (p + q - 1) (p + q) (p + q + 1) (by omega) rfl ≫ eᵣ.inv }

/-- Native homology data at the same finite stage, with both old and
new cuts presented at their actual natural-number offsets. This makes
the induction's object and map boundaries explicit without changing S1. -/
def dualResolutionFiniteCyclePageData (p q : ℤ) (k : ℕ) :
    (((K.dualResolutionTailSpectralSequence).page (1 + (k : ℤ)) (by omega)).sc'
      (p - (1 + (k : ℤ)), q + (1 + (k : ℤ)) - 1)
      (p, q) (p + (1 + (k : ℤ)), q + 1 - (1 + (k : ℤ)))).HomologyData :=
  K.dualResolutionTailSpectralObject.spectralSequenceHomologyData
    CategoryTheory.Abelian.SpectralObject.coreE₁DecreasingCohomological
    (1 + (k : ℤ)) (1 + ((k + 1 : ℕ) : ℤ)) (by omega) (by omega)
    (p - (1 + (k : ℤ)), q + (1 + (k : ℤ)) - 1)
    (p, q) (p + (1 + (k : ℤ)), q + 1 - (1 + (k : ℤ)))
    ((ComplexShape.up' (((1 + (k : ℤ)), 1 - (1 + (k : ℤ))) : ℤ × ℤ)).prev_eq' (by
      change (p - (1 + (k : ℤ)), q + (1 + (k : ℤ)) - 1) +
        ((1 + (k : ℤ)), 1 - (1 + (k : ℤ))) = (p, q)
      ext <;> simp <;> omega))
    ((ComplexShape.up' (((1 + (k : ℤ)), 1 - (1 + (k : ℤ))) : ℤ × ℤ)).next_eq' (by
      change (p, q) + ((1 + (k : ℤ)), 1 - (1 + (k : ℤ))) =
        (p + (1 + (k : ℤ)), q + 1 - (1 + (k : ℤ)))
      ext <;> simp <;> omega))
    ((-p - 1 - ((k + 1 : ℕ) : ℤ) : ℤ) : EInt)
    ((-p - 1 - (k : ℤ) : ℤ) : EInt)
    ((-p - 1 : ℤ) : EInt) ((-p : ℤ) : EInt)
    ((-p + (k : ℤ) : ℤ) : EInt) ((-p + ((k + 1 : ℕ) : ℤ) : ℤ) : EInt)
    (by congr 1 <;> omega) (by congr 1 <;> omega) rfl rfl
    (by congr 1 <;> omega) (by congr 1 <;> omega)
    (p + q - 1) (p + q) (p + q + 1) rfl (by omega) rfl

/-- The page-cycle representative at a finite offset is the native
left homology-data object with those same old and new interval cuts. -/
def dualResolutionFinitePageCyclesIso (p q : ℤ) (k : ℕ) :
    ((K.dualResolutionTailSpectralSequence).page (1 + (k : ℤ)) (by omega)).cycles (p, q) ≅
      (K.dualResolutionFiniteCyclePageData p q k).left.K :=
  (((K.dualResolutionTailSpectralSequence).page (1 + (k : ℤ)) (by omega)).cyclesIsoSc'
    (p - (1 + (k : ℤ)), q + (1 + (k : ℤ)) - 1)
    (p, q) (p + (1 + (k : ℤ)), q + 1 - (1 + (k : ℤ)))
    ((ComplexShape.up' (((1 + (k : ℤ)), 1 - (1 + (k : ℤ))) : ℤ × ℤ)).prev_eq' (by
      change (p - (1 + (k : ℤ)), q + (1 + (k : ℤ)) - 1) +
        ((1 + (k : ℤ)), 1 - (1 + (k : ℤ))) = (p, q)
      ext <;> simp <;> omega))
    ((ComplexShape.up' (((1 + (k : ℤ)), 1 - (1 + (k : ℤ))) : ℤ × ℤ)).next_eq' (by
      change (p, q) + ((1 + (k : ℤ)), 1 - (1 + (k : ℤ))) =
        (p + (1 + (k : ℤ)), q + 1 - (1 + (k : ℤ)))
      ext <;> simp <;> omega))) ≪≫
    (K.dualResolutionFiniteCyclePageData p q k).left.cyclesIso

/-- The finite-offset cycle comparison retains the actual inclusion
into the page `1+k` object. -/
@[reassoc]
theorem dualResolutionFinitePageCyclesIso_inclusion (p q : ℤ) (k : ℕ) :
    (K.dualResolutionFinitePageCyclesIso p q k).hom ≫
        (K.dualResolutionFiniteCyclePageData p q k).left.i =
      ((K.dualResolutionTailSpectralSequence).page (1 + (k : ℤ)) (by omega)).iCycles (p, q) := by
  rw [Category.assoc,
    CategoryTheory.ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i]
  exact HomologicalComplex.cyclesIsoSc'_hom_iCycles _ _ _ _ _ _

/-- The nonrecursive finite cycle objects satisfy the actual native
successor pullback relation. In particular the left homology-data object
is not mistaken for the finite cycle object itself. -/
def dualResolutionFiniteCycleStageSuccessorComparison (p q : ℤ) (k : ℕ) :
    Σ' e : pullback (K.dualResolutionFiniteCycleStage p q k).proj
      (((K.dualResolutionTailSpectralSequence).page (1 + (k : ℤ)) (by omega)).iCycles (p, q)) ≅
        (K.dualResolutionFiniteCycleStage p q (k + 1)).obj,
      e.hom ≫ (K.dualResolutionFiniteCycleStage p q (k + 1)).incl =
          pullback.fst _ _ ≫ (K.dualResolutionFiniteCycleStage p q k).incl ∧
        e.hom ≫ (K.dualResolutionFiniteCycleStage p q (k + 1)).proj =
          pullback.snd _ _ ≫
            ((K.dualResolutionTailSpectralSequence).page (1 + (k : ℤ)) (by omega)).homologyπ (p, q) ≫
              ((K.dualResolutionTailSpectralSequence).iso
                (1 + (k : ℤ)) (1 + ((k + 1 : ℕ) : ℤ)) (p, q) (by omega) (by omega)).hom := by
  let X := K.dualResolutionTailSpectralObject
  let u := homOfLE (show ((-p - 1 - ((k + 1 : ℕ) : ℤ) : ℤ) : EInt) ≤
    ((-p - 1 - (k : ℤ) : ℤ) : EInt) by simp <;> omega)
  let f := homOfLE (show ((-p - 1 - (k : ℤ) : ℤ) : EInt) ≤
    ((-p - 1 : ℤ) : EInt) by simp <;> omega)
  let g := homOfLE (show ((-p - 1 : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp)
  let h := homOfLE (show ((-p : ℤ) : EInt) ≤ ((-p + (k : ℤ) : ℤ) : EInt) by simp)
  let v := homOfLE (show ((-p + (k : ℤ) : ℤ) : EInt) ≤
    ((-p + ((k + 1 : ℕ) : ℤ) : ℤ) : EInt) by simp)
  let π := X.πE f g h (p + q - 1) (p + q) (p + q + 1) (by omega) rfl
  let e := X.map (u ≫ f) g h f g h
    (CategoryTheory.ComposableArrows.fourδ₁Toδ₀ u f g h (u ≫ f) rfl)
    (p + q - 1) (p + q) (p + q + 1) (by omega) rfl
  let ePage := X.spectralSequencePageXIso
    CategoryTheory.Abelian.SpectralObject.coreE₁DecreasingCohomological
    (1 + (k : ℤ)) (by omega) (p, q)
    ((-p - 1 - (k : ℤ) : ℤ) : EInt) ((-p - 1 : ℤ) : EInt)
    ((-p : ℤ) : EInt) ((-p + (k : ℤ) : ℤ) : EInt)
    (by congr 1 <;> omega) rfl rfl (by congr 1 <;> omega)
    (p + q - 1) (p + q) (p + q + 1) rfl (by omega) rfl
  let eCycles := K.dualResolutionFinitePageCyclesIso p q k
  let a := K.dualResolutionFiniteCyclePageData p q k
  have hπ : (K.dualResolutionFiniteCycleStage p q k).proj ≫ ePage.hom = π := by
    dsimp only [dualResolutionFiniteCycleStage]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hiData : (K.dualResolutionFiniteCyclePageData p q k).left.i = e ≫ ePage.inv := by
    simp only [dualResolutionFiniteCyclePageData,
      CategoryTheory.Abelian.SpectralObject.spectralSequenceHomologyData_left_i] <;> rfl
  have hi :
      (((K.dualResolutionTailSpectralSequence).page (1 + (k : ℤ)) (by omega)).iCycles (p, q)) ≫
          ePage.hom = eCycles.hom ≫ e := by
    rw [← dualResolutionFinitePageCyclesIso_inclusion, Category.assoc, hiData,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let m := pullback.map
    (K.dualResolutionFiniteCycleStage p q k).proj
    (((K.dualResolutionTailSpectralSequence).page (1 + (k : ℤ)) (by omega)).iCycles (p, q))
    π e (𝟙 _) eCycles.hom ePage.hom
    (by simpa only [Category.id_comp] using hπ) hi
  letI : IsIso m := by dsimp only [m]; infer_instance
  let b := X.cyclesLeftRestrictionPullbackIso u f g h
    (p + q - 1) (p + q) (p + q + 1) (by omega) rfl
  let c := X.cyclesMap (u ≫ f) g f g
    (CategoryTheory.ComposableArrows.threeδ₁Toδ₀ u f g (u ≫ f) rfl) (p + q)
  let π' := X.πE (u ≫ f) g h (p + q - 1) (p + q) (p + q + 1) (by omega) rfl
  have hc : c ≫ X.iCycles f g (p + q) = X.iCycles (u ≫ f) g (p + q) := by
    simpa only [CategoryTheory.Functor.map_id, Category.comp_id] using
      X.cyclesMap_i (u ≫ f) g f g
        (CategoryTheory.ComposableArrows.threeδ₁Toδ₀ u f g (u ≫ f) rfl)
        (𝟙 _) (p + q) (by cat_disch)
  have hb_fst : b.inv ≫ c = pullback.fst π e := by
    rw [← X.cyclesLeftRestrictionPullbackIso_fst u f g h
      (p + q - 1) (p + q) (p + q + 1) (by omega) rfl,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hb_snd : b.inv ≫ π' = pullback.snd π e := by
    rw [← X.cyclesLeftRestrictionPullbackIso_snd u f g h
      (p + q - 1) (p + q) (p + q + 1) (by omega) rfl,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  let eNext := X.spectralSequencePageXIso
    CategoryTheory.Abelian.SpectralObject.coreE₁DecreasingCohomological
    (1 + ((k + 1 : ℕ) : ℤ)) (by omega) (p, q)
    ((-p - 1 - ((k + 1 : ℕ) : ℤ) : ℤ) : EInt) ((-p - 1 : ℤ) : EInt)
    ((-p : ℤ) : EInt) ((-p + ((k + 1 : ℕ) : ℤ) : ℤ) : EInt)
    (by congr 1 <;> omega) rfl rfl (by congr 1 <;> omega)
    (p + q - 1) (p + q) (p + q + 1) rfl (by omega) rfl
  have hDataπ : a.left.π =
      X.map (u ≫ f) g h (u ≫ f) g (h ≫ v)
        (CategoryTheory.ComposableArrows.fourδ₄Toδ₃ (u ≫ f) g h v (h ≫ v) rfl)
        (p + q - 1) (p + q) (p + q + 1) (by omega) rfl := by
    simp only [a, dualResolutionFiniteCyclePageData,
      CategoryTheory.Abelian.SpectralObject.spectralSequenceHomologyData_left_π] <;> rfl
  have hRight : π' ≫ a.left.π =
      X.πE (u ≫ f) g (h ≫ v)
        (p + q - 1) (p + q) (p + q + 1) (by omega) rfl := by
    rw [hDataπ]
    simpa only [CategoryTheory.Abelian.SpectralObject.cyclesMap_id,
      Category.id_comp] using
      X.πE_map (u ≫ f) g h (u ≫ f) g (h ≫ v)
        (CategoryTheory.ComposableArrows.fourδ₄Toδ₃ (u ≫ f) g h v (h ≫ v) rfl)
        (𝟙 _) (p + q - 1) (p + q) (p + q + 1) (by cat_disch) (by omega) rfl
  have hNext : (K.dualResolutionFiniteCycleStage p q (k + 1)).proj =
      π' ≫ a.left.π ≫ eNext.inv := by
    rw [← Category.assoc, hRight]
    rfl
  have hStep : eCycles.hom ≫ a.left.π ≫ eNext.inv =
      ((K.dualResolutionTailSpectralSequence).page (1 + (k : ℤ)) (by omega)).homologyπ (p, q) ≫
        ((K.dualResolutionTailSpectralSequence).iso
          (1 + (k : ℤ)) (1 + ((k + 1 : ℕ) : ℤ)) (p, q) (by omega) (by omega)).hom := by
    dsimp only [eCycles, dualResolutionFinitePageCyclesIso, Iso.trans_hom]
    rw [Category.assoc,
      ← CategoryTheory.ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom]
    rw [X.spectralSequence_iso
      CategoryTheory.Abelian.SpectralObject.coreE₁DecreasingCohomological
      (1 + (k : ℤ)) (1 + ((k + 1 : ℕ) : ℤ)) (by omega) (by omega)
      (p - (1 + (k : ℤ)), q + (1 + (k : ℤ)) - 1)
      (p, q) (p + (1 + (k : ℤ)), q + 1 - (1 + (k : ℤ)))
      ((ComplexShape.up' (((1 + (k : ℤ)), 1 - (1 + (k : ℤ))) : ℤ × ℤ)).prev_eq' (by
        change (p - (1 + (k : ℤ)), q + (1 + (k : ℤ)) - 1) +
          ((1 + (k : ℤ)), 1 - (1 + (k : ℤ))) = (p, q)
        ext <;> simp <;> omega))
      ((ComplexShape.up' (((1 + (k : ℤ)), 1 - (1 + (k : ℤ))) : ℤ × ℤ)).next_eq' (by
        change (p, q) + ((1 + (k : ℤ)), 1 - (1 + (k : ℤ))) =
          (p + (1 + (k : ℤ)), q + 1 - (1 + (k : ℤ)))
        ext <;> simp <;> omega))
      ((-p - 1 - ((k + 1 : ℕ) : ℤ) : ℤ) : EInt)
      ((-p - 1 - (k : ℤ) : ℤ) : EInt)
      ((-p - 1 : ℤ) : EInt) ((-p : ℤ) : EInt)
      ((-p + (k : ℤ) : ℤ) : EInt) ((-p + ((k + 1 : ℕ) : ℤ) : ℤ) : EInt)
      (by congr 1 <;> omega) (by congr 1 <;> omega) rfl rfl
      (by congr 1 <;> omega) (by congr 1 <;> omega)
      (p + q - 1) (p + q) (p + q + 1) rfl (by omega) rfl]
    simp only [Iso.trans_hom, Category.assoc]
    rw [HomologicalComplex.π_homologyIsoSc'_hom]
  let eTotal := asIso m ≪≫ b.symm
  change Σ' eTotal' : _ ≅ X.cycles (u ≫ f) g (p + q), _
  refine ⟨eTotal, ?_, ?_⟩
  · dsimp only [eTotal, Iso.trans_hom, Iso.symm_hom, asIso_hom,
      dualResolutionFiniteCycleStage]
    rw [Category.assoc, ← hc, ← Category.assoc, hb_fst]
    simp only [m, pullback.map, Category.assoc, pullback.lift_fst, Category.id_comp]
  · rw [hNext]
    dsimp only [eTotal, Iso.trans_hom, Iso.symm_hom, asIso_hom]
    rw [Category.assoc, ← Category.assoc b.inv π', hb_snd]
    simp only [m, pullback.map, Category.assoc, pullback.lift_snd]
    rw [hStep]

/-- The nonrecursive finite cycle successor isomorphism, with its
inclusion and projection compatibility supplied by the same construction. -/
def dualResolutionFiniteCycleStageSuccIso (p q : ℤ) (k : ℕ) :
    pullback (K.dualResolutionFiniteCycleStage p q k).proj
      (((K.dualResolutionTailSpectralSequence).page (1 + (k : ℤ)) (by omega)).iCycles (p, q)) ≅
        (K.dualResolutionFiniteCycleStage p q (k + 1)).obj :=
  (K.dualResolutionFiniteCycleStageSuccessorComparison p q k).1

/-- The recursive initial-page stage equals the actual nonrecursive
finite interval-cycle stage, retaining both its start-page inclusion and
its canonical projection to the page `1+k`. -/
def dualResolutionFiniteCycleStageComparison (p q : ℤ) :
    ∀ k : ℕ, Σ' e :
      (CategoryTheory.SpectralSequence.initialPageStage
        K.dualResolutionTailSpectralSequence (p, q) k).obj ≅
          (K.dualResolutionFiniteCycleStage p q k).obj,
      e.hom ≫ (K.dualResolutionFiniteCycleStage p q k).incl =
          (CategoryTheory.SpectralSequence.initialPageStage
            K.dualResolutionTailSpectralSequence (p, q) k).incl ∧
        e.hom ≫ (K.dualResolutionFiniteCycleStage p q k).proj =
          (CategoryTheory.SpectralSequence.initialPageStage
            K.dualResolutionTailSpectralSequence (p, q) k).proj
  | 0 => by
      let X := K.dualResolutionTailSpectralObject
      let g := homOfLE (show ((-p - 1 : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp)
      let e₁ := X.spectralSequenceFirstPageXIso
        CategoryTheory.Abelian.SpectralObject.coreE₁DecreasingCohomological
        (p, q) ((-p - 1 : ℤ) : EInt) ((-p : ℤ) : EInt) rfl rfl (p + q) rfl
      let eH := X.cyclesIsoH g (p + q) (p + q + 1) rfl
      have hCycle : X.iCycles (𝟙 _) g (p + q) = eH.hom := by
        apply (cancel_epi eH.inv).1
        simp only [eH, CategoryTheory.Abelian.SpectralObject.cyclesIsoH_inv,
          CategoryTheory.Abelian.SpectralObject.toCycles_i,
          CategoryTheory.Functor.map_id, Category.comp_id, Iso.inv_hom_id]
      let e : (CategoryTheory.SpectralSequence.initialPageStage
          K.dualResolutionTailSpectralSequence (p, q) 0).obj ≅
            (K.dualResolutionFiniteCycleStage p q 0).obj := by
        simpa only [dualResolutionFiniteCycleStage,
          CategoryTheory.SpectralSequence.initialPageStage,
          Nat.cast_zero, sub_zero, add_zero] using e₁ ≪≫ eH.symm
      have hIncl : e.hom ≫ (K.dualResolutionFiniteCycleStage p q 0).incl =
          (CategoryTheory.SpectralSequence.initialPageStage
            K.dualResolutionTailSpectralSequence (p, q) 0).incl := by
        simp only [e, dualResolutionFiniteCycleStage,
          CategoryTheory.SpectralSequence.initialPageStage,
          Nat.cast_zero, sub_zero, add_zero, Iso.trans_hom, Iso.symm_hom,
          Category.assoc, CategoryTheory.Abelian.SpectralObject.cyclesIsoH_inv,
          CategoryTheory.Abelian.SpectralObject.toCycles_i,
          CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]
      have hZero : (K.dualResolutionFiniteCycleStage p q 0).proj =
          (K.dualResolutionFiniteCycleStage p q 0).incl := by
        dsimp only [dualResolutionFiniteCycleStage]
        simp only [Nat.cast_zero, sub_zero, add_zero]
        rw [← X.cyclesIsoH_hom_EIsoH_inv
          (p + q - 1) (p + q) (p + q + 1) (by omega) rfl g,
          X.spectralSequenceFirstPageXIso_inv
            CategoryTheory.Abelian.SpectralObject.coreE₁DecreasingCohomological
            (p, q) ((-p - 1 : ℤ) : EInt) ((-p : ℤ) : EInt) rfl rfl
            (p + q - 1) (p + q) (p + q + 1) rfl (by omega) rfl]
        simp only [Category.assoc, hCycle]
      refine ⟨e, hIncl, ?_⟩
      rw [hZero, hIncl]
      rfl
  | k + 1 => by
      let a := K.dualResolutionFiniteCycleStageComparison p q k
      let s := CategoryTheory.SpectralSequence.initialPageStage
        K.dualResolutionTailSpectralSequence (p, q) k
      let t := K.dualResolutionFiniteCycleStage p q k
      let i := ((K.dualResolutionTailSpectralSequence).page
        (1 + (k : ℤ)) (by omega)).iCycles (p, q)
      let m := pullback.map s.proj i t.proj i a.1.hom (𝟙 _) (𝟙 _)
        (by simpa only [Category.comp_id] using a.2.2.symm) (by simp)
      letI : IsIso m := by dsimp only [m]; infer_instance
      let b := K.dualResolutionFiniteCycleStageSuccessorComparison p q k
      let e := asIso m ≪≫ b.1
      change Σ' e' : pullback s.proj i ≅
          (K.dualResolutionFiniteCycleStage p q (k + 1)).obj, _
      refine ⟨e, ?_, ?_⟩
      · dsimp only [e, Iso.trans_hom, asIso_hom]
        rw [Category.assoc, b.2.1]
        simp only [m, pullback.map, Category.assoc, pullback.lift_fst]
        rw [a.2.1]
        rfl
      · dsimp only [e, Iso.trans_hom, asIso_hom]
        rw [Category.assoc, b.2.2]
        simp only [m, pullback.map, Category.assoc, pullback.lift_snd,
          Category.id_comp, Category.comp_id]
        rfl

/-- The actual recursive Z subobject equals the nonrecursive finite
interval-kernel inclusion in the same first page, at every offset. -/
theorem dualResolutionInitialCycleStage_eq_finite (p q : ℤ) (k : ℕ) :
    CategoryTheory.SpectralSequence.initialPageCycleSubobject
        K.dualResolutionTailSpectralSequence (p, q) k =
      Subobject.mk (K.dualResolutionFiniteCycleStage p q k).incl := by
  letI := (CategoryTheory.SpectralSequence.initialPageStage
    K.dualResolutionTailSpectralSequence (p, q) k).mono_incl
  letI := (K.dualResolutionFiniteCycleStage p q k).mono_incl
  exact Subobject.mk_eq_mk_of_comm _ _
    (K.dualResolutionFiniteCycleStageComparison p q k).1
    (K.dualResolutionFiniteCycleStageComparison p q k).2.1

/-- Boundary kernels are transported by the same nonrecursive finite
stage comparison and its actual equality of page projections. -/
def dualResolutionInitialFiniteBoundaryKernelIso (p q : ℤ) (k : ℕ) :
    kernel (CategoryTheory.SpectralSequence.initialPageStage
      K.dualResolutionTailSpectralSequence (p, q) k).proj ≅
        kernel (K.dualResolutionFiniteCycleStage p q k).proj :=
  kernel.mapIso
    (CategoryTheory.SpectralSequence.initialPageStage
      K.dualResolutionTailSpectralSequence (p, q) k).proj
    (K.dualResolutionFiniteCycleStage p q k).proj
    (K.dualResolutionFiniteCycleStageComparison p q k).1 (Iso.refl _) (by
      rw [Iso.refl_hom, Category.comp_id]
      exact (K.dualResolutionFiniteCycleStageComparison p q k).2.2.symm)

/-- The actual recursive B subobject equals the kernel of the actual
finite-stage `πE` projection, included through that same finite cycle object. -/
theorem dualResolutionInitialBoundaryStage_eq_finite (p q : ℤ) (k : ℕ) :
    CategoryTheory.SpectralSequence.initialPageBoundarySubobject
        K.dualResolutionTailSpectralSequence (p, q) k =
      Subobject.mk (kernel.ι (K.dualResolutionFiniteCycleStage p q k).proj ≫
        (K.dualResolutionFiniteCycleStage p q k).incl) := by
  letI := (CategoryTheory.SpectralSequence.initialPageStage
    K.dualResolutionTailSpectralSequence (p, q) k).mono_incl
  letI := (K.dualResolutionFiniteCycleStage p q k).mono_incl
  apply Subobject.mk_eq_mk_of_comm _ _ (K.dualResolutionInitialFiniteBoundaryKernelIso p q k)
  dsimp only [dualResolutionInitialFiniteBoundaryKernelIso, kernel.mapIso, kernel.map]
  rw [← Category.assoc, kernel.lift_ι, Category.assoc,
    (K.dualResolutionFiniteCycleStageComparison p q k).2.1]

/-- The physical finite-image model agrees with the actual finite S1
cycle stage. Both literal cutoff equalities are transported together with
the original inclusion into cohomology of the physical first layer. -/
def dualResolutionPhysicalFiniteCycleStageComparison (p q : ℤ) (k : ℕ) :
    Σ' e : image (HomologicalComplex.homologyMap
      (K.dualResolutionFiniteQuotientToFirstLayer p (1 + (k : ℤ)) (by omega)) (p + q)) ≅
        (K.dualResolutionFiniteCycleStage p q k).obj,
      e.hom ≫ (K.dualResolutionFiniteCycleStage p q k).incl ≫
          (K.dualResolutionTailSpectralSequenceE1PhysicalIso p q).hom =
        image.ι (HomologicalComplex.homologyMap
          (K.dualResolutionFiniteQuotientToFirstLayer p (1 + (k : ℤ)) (by omega)) (p + q)) := by
  let X := K.dualResolutionTailSpectralObject
  let data := CategoryTheory.Abelian.SpectralObject.coreE₁DecreasingCohomological
  let c := ((-p : ℤ) : EInt)
  let indexIso {a₁ a₂ b₁ b₂ : EInt}
      (hab₁ : a₁ ≤ b₁) (hbc₁ : b₁ ≤ c) (hab₂ : a₂ ≤ b₂) (hbc₂ : b₂ ≤ c)
      (ha : a₁ = a₂) (hb : b₁ = b₂) :
      X.cycles (homOfLE hab₁) (homOfLE hbc₁) (p + q) ≅
        X.cycles (homOfLE hab₂) (homOfLE hbc₂) (p + q) := by
    subst a₂
    subst b₂
    exact Iso.refl _
  have index_inclusion {a₁ a₂ b₁ b₂ : EInt}
      (hab₁ : a₁ ≤ b₁) (hbc₁ : b₁ ≤ c) (hab₂ : a₂ ≤ b₂) (hbc₂ : b₂ ≤ c)
      (ha : a₁ = a₂) (hb : b₁ = b₂)
      (hi₁ : b₁ = data.i₁ (p, q)) (hi₂ : b₂ = data.i₁ (p, q)) :
      (indexIso hab₁ hbc₁ hab₂ hbc₂ ha hb).hom ≫
          X.iCycles (homOfLE hab₂) (homOfLE hbc₂) (p + q) ≫
            (X.spectralSequenceFirstPageXIso data (p, q) b₂ c hi₂ rfl (p + q) rfl).inv ≫
              (X.spectralSequenceFirstPageXIso data (p, q) b₁ c hi₁ rfl (p + q) rfl).hom =
        X.iCycles (homOfLE hab₁) (homOfLE hbc₁) (p + q) := by
    subst a₂
    subst b₂
    simp only [indexIso, Iso.refl_hom, Category.id_comp, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  let hab₁ : ((-(p + (1 + (k : ℤ))) : ℤ) : EInt) ≤ ((-(p + 1) : ℤ) : EInt) := by
    simp <;> omega
  let hbc₁ : ((-(p + 1) : ℤ) : EInt) ≤ c := by simp <;> omega
  let hab₂ : ((-p - 1 - (k : ℤ) : ℤ) : EInt) ≤ ((-p - 1 : ℤ) : EInt) := by
    simp <;> omega
  let hbc₂ : ((-p - 1 : ℤ) : EInt) ≤ c := by simp
  have ha : ((-(p + (1 + (k : ℤ))) : ℤ) : EInt) = ((-p - 1 - (k : ℤ) : ℤ) : EInt) := by
    congr 1 <;> omega
  have hb : ((-(p + 1) : ℤ) : EInt) = ((-p - 1 : ℤ) : EInt) := by
    congr 1 <;> omega
  let eCut := indexIso hab₁ hbc₁ hab₂ hbc₂ ha hb
  let ePhysical := K.dualResolutionPhysicalFiniteImageCyclesIso p (1 + (k : ℤ)) (p + q) (by omega)
  let e := ePhysical ≪≫ eCut
  change Σ' e' : _ ≅ X.cycles (homOfLE hab₂) (homOfLE hbc₂) (p + q), _
  refine ⟨e, ?_⟩
  have hIndex := index_inclusion hab₁ hbc₁ hab₂ hbc₂ ha hb
    (by congr 1 <;> omega) rfl
  dsimp only [e, Iso.trans_hom, dualResolutionFiniteCycleStage,
    dualResolutionTailSpectralSequenceE1PhysicalIso, Iso.trans_hom]
  simp only [Category.assoc]
  rw [← Category.assoc
    (X.iCycles (homOfLE hab₂) (homOfLE hbc₂) (p + q)),
    ← Category.assoc eCut.hom, hIndex]
  exact K.dualResolutionPhysicalFiniteImageCyclesIso_inclusion
    p (1 + (k : ℤ)) (p + q) (by omega)

/-- Transporting the genuine recursive Z-stage inclusion to the
physical first-layer cohomology gives exactly its physical finite-quotient image. -/
theorem dualResolutionInitialCycleStage_physical_image (p q : ℤ) (k : ℕ) :
    Subobject.mk
        ((CategoryTheory.SpectralSequence.initialPageStage
          K.dualResolutionTailSpectralSequence (p, q) k).incl ≫
            (K.dualResolutionTailSpectralSequenceE1PhysicalIso p q).hom) =
      K.dualResolutionFiniteQuotientHomologyImage p (1 + (k : ℤ)) (p + q) (by omega) := by
  let a := K.dualResolutionFiniteCycleStageComparison p q k
  let b := K.dualResolutionPhysicalFiniteCycleStageComparison p q k
  let e := a.1 ≪≫ b.1.symm
  letI := (CategoryTheory.SpectralSequence.initialPageStage
    K.dualResolutionTailSpectralSequence (p, q) k).mono_incl
  apply Subobject.mk_eq_mk_of_comm _ _ e
  have hb : b.1.inv ≫
      image.ι (HomologicalComplex.homologyMap
        (K.dualResolutionFiniteQuotientToFirstLayer p (1 + (k : ℤ)) (by omega)) (p + q)) =
        (K.dualResolutionFiniteCycleStage p q k).incl ≫
          (K.dualResolutionTailSpectralSequenceE1PhysicalIso p q).hom := by
    rw [← b.2, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  dsimp only [e, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, hb, ← Category.assoc, a.2.1]

section InfinitePhysicalSubobjects

variable [LocallySmall.{v} D] [WellPowered.{v} D] [HasWidePullbacks.{v} D]
  [HasCoproducts.{v} D]

/-- The actual SAME-S infinite cycle subobject, transported through
the original first-page physical comparison, is the intersection of the
actual physical finite-quotient cohomology images. -/
theorem dualResolutionInitialCyclesInfinity_physical_images (p q : ℤ) :
    (Subobject.map (K.dualResolutionTailSpectralSequenceE1PhysicalIso p q).hom).obj
        (CategoryTheory.SpectralSequence.initialPageCyclesInfinity
          K.dualResolutionTailSpectralSequence (p, q)) =
      ⨅ k : ℕ, K.dualResolutionFiniteQuotientHomologyImage p (1 + (k : ℤ)) (p + q) (by omega) := by
  let e := Subobject.mapIsoToOrderIso (K.dualResolutionTailSpectralSequenceE1PhysicalIso p q)
  change e (⨅ k : ℕ, CategoryTheory.SpectralSequence.initialPageCycleSubobject
      K.dualResolutionTailSpectralSequence (p, q) k) = _
  rw [e.map_iInf]
  apply iInf_congr
  intro k
  letI := (CategoryTheory.SpectralSequence.initialPageStage
    K.dualResolutionTailSpectralSequence (p, q) k).mono_incl
  change (Subobject.map (K.dualResolutionTailSpectralSequenceE1PhysicalIso p q).hom).obj
      (Subobject.mk (CategoryTheory.SpectralSequence.initialPageStage
        K.dualResolutionTailSpectralSequence (p, q) k).incl) = _
  rw [Subobject.map_mk]
  exact K.dualResolutionInitialCycleStage_physical_image p q k

section ExactProductsInfiniteCycles

variable [HasCountableProducts D] [CountableAB4Star D]

/-- The intersection of the actual finite first-layer images is the
kernel of the original connecting map followed by the canonical
inverse-cohomology comparison. The one-column term is retained through
antitonicity; each higher-tail quotient uses its original endpoint. -/
theorem dualResolutionFiniteImagesInfinity_eq_inverse_connecting_kernel (p n : ℤ) :
    (⨅ k : ℕ, K.dualResolutionFiniteQuotientHomologyImage
      p (1 + (k : ℤ)) n (by omega)) =
        Subobject.mk (kernel.ι (K.dualResolutionTailFirstLayerInverseConnecting p n)) := by
  let J := ⨅ k : ℕ, K.dualResolutionFiniteQuotientHomologyImage
    p (1 + (k : ℤ)) n (by omega)
  let δ := K.dualResolutionTailFirstLayerConnecting p n
  let t := fun k : ℕ => HomologicalComplex.homologyMap
    ((K.dualResolutionFiniteQuotientCone (p + 1)).π.app (Opposite.op k)) (n + 1)
  have hcut (k : ℕ) :
      Subobject.mk (kernel.ι (δ ≫ t k)) =
        K.dualResolutionFiniteQuotientHomologyImage p (2 + (k : ℤ)) n (by omega) := by
    have h : (p + 1) + (1 + (k : ℤ)) = p + (2 + (k : ℤ)) := by omega
    simpa only [δ, t, dualResolutionFiniteQuotientCone_π, h] using
      (K.dualResolutionFiniteQuotientHomologyImage_eq_connecting_kernel
        p (2 + (k : ℤ)) n (by omega)).symm
  have hnext (k : ℕ) :
      J ≤ K.dualResolutionFiniteQuotientHomologyImage p (2 + (k : ℤ)) n (by omega) := by
    have h : 1 + ((k + 1 : ℕ) : ℤ) = 2 + (k : ℤ) := by omega
    simpa only [h] using
      (iInf_le (fun j : ℕ => K.dualResolutionFiniteQuotientHomologyImage
        p (1 + (j : ℤ)) n (by omega)) (k + 1))
  apply le_antisymm
  · change J ≤ _
    have hz : J.arrow ≫ K.dualResolutionTailFirstLayerInverseConnecting p n = 0 := by
      apply (K.dualResolutionTailFirstLayerInverseConnecting_comp_eq_zero_iff p n J.arrow).2
      intro k
      have hk : J ≤ Subobject.mk (kernel.ι (δ ≫ t k)) := by
        rw [hcut]
        exact hnext k
      let a := Subobject.ofLEMk J (kernel.ι (δ ≫ t k)) hk
      calc
        J.arrow ≫ δ ≫ t k = (a ≫ kernel.ι (δ ≫ t k)) ≫ δ ≫ t k := by
          rw [Subobject.ofLEMk_comp]
        _ = a ≫ kernel.ι (δ ≫ t k) ≫ (δ ≫ t k) := by
          simp only [Category.assoc]
        _ = 0 := by rw [kernel.condition, comp_zero]
    exact Subobject.le_mk_of_comm
      (kernel.lift _ J.arrow hz) (kernel.lift_ι _ _ _)
  · refine le_iInf (fun k => ?_)
    let x := kernel.ι (K.dualResolutionTailFirstLayerInverseConnecting p n)
    have hx := (K.dualResolutionTailFirstLayerInverseConnecting_comp_eq_zero_iff p n x).1
      (kernel.condition (K.dualResolutionTailFirstLayerInverseConnecting p n))
    have hk : Subobject.mk x ≤ Subobject.mk (kernel.ι (δ ≫ t k)) :=
      Subobject.mk_le_mk_of_comm (kernel.lift _ x (hx k)) (kernel.lift_ι _ _ _)
    rw [hcut] at hk
    exact hk.trans (K.dualResolutionFiniteQuotientHomologyImage_antitone
      p (1 + (k : ℤ)) (2 + (k : ℤ)) n (by omega) (by omega))

/-- The genuine SAME-S infinite cycle subobject, transported through
the original first-page physical comparison, is the actual inverse
connecting kernel. Its possible image obstruction is retained. -/
theorem dualResolutionInitialCyclesInfinity_physical_inverse_kernel (p q : ℤ) :
    (Subobject.map (K.dualResolutionTailSpectralSequenceE1PhysicalIso p q).hom).obj
        (CategoryTheory.SpectralSequence.initialPageCyclesInfinity
          K.dualResolutionTailSpectralSequence (p, q)) =
      Subobject.mk (kernel.ι
        (K.dualResolutionTailFirstLayerInverseConnecting p (p + q))) := by
  rw [dualResolutionInitialCyclesInfinity_physical_images,
    dualResolutionFiniteImagesInfinity_eq_inverse_connecting_kernel]

end ExactProductsInfiniteCycles

/-- The actual SAME-S infinite boundaries transport to the union of
the actual finite-stage projection kernels, with every original inclusion
and page projection retained. -/
theorem dualResolutionInitialBoundariesInfinity_physical_kernels (p q : ℤ) :
    (Subobject.map (K.dualResolutionTailSpectralSequenceE1PhysicalIso p q).hom).obj
        (CategoryTheory.SpectralSequence.initialPageBoundariesInfinity
          K.dualResolutionTailSpectralSequence (p, q)) =
      ⨆ k : ℕ, Subobject.mk
        (kernel.ι (K.dualResolutionFiniteCycleStage p q k).proj ≫
          (K.dualResolutionFiniteCycleStage p q k).incl ≫
            (K.dualResolutionTailSpectralSequenceE1PhysicalIso p q).hom) := by
  let e := Subobject.mapIsoToOrderIso (K.dualResolutionTailSpectralSequenceE1PhysicalIso p q)
  change e (⨆ k : ℕ, CategoryTheory.SpectralSequence.initialPageBoundarySubobject
      K.dualResolutionTailSpectralSequence (p, q) k) = _
  rw [e.map_iSup]
  apply iSup_congr
  intro k
  rw [dualResolutionInitialBoundaryStage_eq_finite]
  letI := (K.dualResolutionFiniteCycleStage p q k).mono_incl
  rw [Subobject.map_mk]
  simp only [Category.assoc]

/-- The genuine SAME-S infinite subquotient expressed in the actual
physical first-layer cohomology object. The infinite cycles and boundaries
are transported through the original first-page comparison. -/
def dualResolutionInitialPageInfinityPhysical (p q : ℤ) : D := by
  let S := K.dualResolutionTailSpectralSequence
  let B := CategoryTheory.SpectralSequence.initialPageBoundariesInfinity S (p, q)
  let Z := CategoryTheory.SpectralSequence.initialPageCyclesInfinity S (p, q)
  let f := (K.dualResolutionTailSpectralSequenceE1PhysicalIso p q).hom
  let B' := Subobject.mk (B.arrow ≫ f)
  let Z' := Subobject.mk (Z.arrow ≫ f)
  have h : B' ≤ Z' := Subobject.mk_le_mk_of_comm
    (Subobject.ofLE B Z (CategoryTheory.SpectralSequence.initialPageBoundariesInfinity_le_cycles S (p, q)))
    (by rw [← Category.assoc, Subobject.ofLE_arrow])
  exact cokernel (Subobject.ofLE B' Z' h)

/-- The original genuine SAME-S Z∞/B∞ quotient agrees with its
physical first-layer subquotient through actual underlying subobject isos
and the original boundary-to-cycle inclusion. No graded outcome is assumed. -/
def dualResolutionInitialPageInfinityPhysicalIso (p q : ℤ) :
    CategoryTheory.SpectralSequence.initialPageInfinity
      K.dualResolutionTailSpectralSequence (p, q) ≅
        K.dualResolutionInitialPageInfinityPhysical p q := by
  let S := K.dualResolutionTailSpectralSequence
  let B := CategoryTheory.SpectralSequence.initialPageBoundariesInfinity S (p, q)
  let Z := CategoryTheory.SpectralSequence.initialPageCyclesInfinity S (p, q)
  let f := (K.dualResolutionTailSpectralSequenceE1PhysicalIso p q).hom
  let B' := Subobject.mk (B.arrow ≫ f)
  let Z' := Subobject.mk (Z.arrow ≫ f)
  have h : B ≤ Z := CategoryTheory.SpectralSequence.initialPageBoundariesInfinity_le_cycles S (p, q)
  have h' : B' ≤ Z' := Subobject.mk_le_mk_of_comm (Subobject.ofLE B Z h)
    (by rw [← Category.assoc, Subobject.ofLE_arrow])
  let eB := (Subobject.underlyingIso (B.arrow ≫ f)).symm
  let eZ := (Subobject.underlyingIso (Z.arrow ≫ f)).symm
  have hw : Subobject.ofLE B Z h ≫ eZ.hom = eB.hom ≫ Subobject.ofLE B' Z' h' := by
    apply (cancel_mono Z'.arrow).1
    simp only [eB, eZ, Iso.symm_hom, Category.assoc,
      Subobject.underlyingIso_arrow, Subobject.ofLE_arrow_assoc, Subobject.ofLE_arrow]
  exact cokernel.mapIso (Subobject.ofLE B Z h) (Subobject.ofLE B' Z' h') eB eZ hw

end InfinitePhysicalSubobjects

end HomologicalComplex₂
