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

public import MathlibExt.Algebra.Homology.FilteredDGPairing.KernelFiltration
public import MathlibExt.Algebra.Homology.SpectralObject.AbutmentFiltration

/-!
# Cochain images and the endpoint abutment

Let a monomorphic cochain diagram have zero bottom object. The quotient
of a piece by the bottom object is canonically that piece: the quotient
projection is an isomorphism because its source map is zero. Its
cohomology comparisons identify the endpoint abutment with total
cohomology and the endpoint image filtration with the cochain image
filtration.

The comparisons compute on the original quotient projections, filtered
cochain maps and image inclusions. The bottom-zero hypothesis concerns
the cochain object itself; it is not inferred from a cohomological bound.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject
open CategoryTheory.Abelian.FilteredDGImages

namespace HomologicalComplex.DGCochainPairing.Filtered

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The actual quotient of one cochain piece by the bottom cochain object. -/
abbrev bottomQuotient (J : EInt ⥤ CochainComplex C ℤ) (i : EInt) : CochainComplex C ℤ :=
  cokernel (J.map (homOfLE (show (⊥ : EInt) ≤ i from bot_le)))

/-- The bottom quotient projection is an isomorphism when the bottom cochain object is zero. -/
def bottomQuotientIso (J : EInt ⥤ CochainComplex C ℤ)
    (hbot : IsZero (J.obj ⊥)) (i : EInt) : bottomQuotient J i ≅ J.obj i := by
  let f := J.map (homOfLE (show (⊥ : EInt) ≤ i from bot_le))
  have hf : f = 0 := hbot.eq_of_src _ _
  letI : IsIso (cokernel.π f) := by rw [hf]; infer_instance
  exact (asIso (cokernel.π f)).symm

/-- The inverse comparison is the original quotient cochain projection. -/
@[simp]
theorem bottomQuotientIso_inv (J : EInt ⥤ CochainComplex C ℤ)
    (hbot : IsZero (J.obj ⊥)) (i : EInt) :
    (bottomQuotientIso J hbot i).inv =
      cokernel.π (J.map (homOfLE (show (⊥ : EInt) ≤ i from bot_le))) := rfl

/-- The bottom quotient comparison reads out the original cochain piece. -/
@[reassoc (attr := simp)]
theorem bottomQuotientIso_projection (J : EInt ⥤ CochainComplex C ℤ)
    (hbot : IsZero (J.obj ⊥)) (i : EInt) :
    cokernel.π (J.map (homOfLE (show (⊥ : EInt) ≤ i from bot_le))) ≫
        (bottomQuotientIso J hbot i).hom = 𝟙 _ := by
  rw [← bottomQuotientIso_inv J hbot i, Iso.inv_hom_id]

/-- The native interval-quotient functor supplies the map between two bottom quotients. -/
abbrev bottomQuotientMap (J : EInt ⥤ CochainComplex C ℤ) {i j : EInt} (f : i ⟶ j) :
    bottomQuotient J i ⟶ bottomQuotient J j :=
  (intervalQuotientFunctor J).map (homMk₁ (𝟙 (⊥ : EInt)) f (by subsingleton))

/-- The bottom quotient map retains the original filtered cochain map. -/
@[reassoc]
theorem bottomQuotientMap_projection (J : EInt ⥤ CochainComplex C ℤ)
    {i j : EInt} (f : i ⟶ j) :
    cokernel.π (J.map (homOfLE (show (⊥ : EInt) ≤ i from bot_le))) ≫
        bottomQuotientMap J f =
      J.map f ≫ cokernel.π (J.map (homOfLE (show (⊥ : EInt) ≤ j from bot_le))) :=
  cokernel.π_desc _ _ _

/-- Bottom quotient comparisons commute with the actual filtered cochain inclusions. -/
@[reassoc]
theorem bottomQuotientIso_naturality (J : EInt ⥤ CochainComplex C ℤ)
    (hbot : IsZero (J.obj ⊥)) {i j : EInt} (f : i ⟶ j) :
    bottomQuotientMap J f ≫ (bottomQuotientIso J hbot j).hom =
      (bottomQuotientIso J hbot i).hom ≫ J.map f := by
  apply (cancel_epi (cokernel.π (J.map (homOfLE (show (⊥ : EInt) ≤ i from bot_le))))).1
  calc
    _ = (J.map f ≫ cokernel.π
        (J.map (homOfLE (show (⊥ : EInt) ≤ j from bot_le)))) ≫
          (bottomQuotientIso J hbot j).hom := by
      rw [← Category.assoc, bottomQuotientMap_projection]
    _ = J.map f := by rw [Category.assoc, bottomQuotientIso_projection, Category.comp_id]
    _ = _ := by rw [← Category.assoc, bottomQuotientIso_projection, Category.id_comp]

/-- The native map of interval quotients induced by an original filtered cochain map. -/
abbrev bottomQuotientCoefficientMap {J J' : EInt ⥤ CochainComplex C ℤ}
    (η : J ⟶ J') (i : EInt) : bottomQuotient J i ⟶ bottomQuotient J' i :=
  (intervalQuotientNatTrans η).app
    (mk₁ (homOfLE (show (⊥ : EInt) ≤ i from bot_le)))

/-- The coefficient action computes on the original cochain quotient projection. -/
@[reassoc]
theorem bottomQuotientCoefficientMap_projection {J J' : EInt ⥤ CochainComplex C ℤ}
    (η : J ⟶ J') (i : EInt) :
    cokernel.π (J.map (homOfLE (show (⊥ : EInt) ≤ i from bot_le))) ≫
        bottomQuotientCoefficientMap η i =
      η.app i ≫ cokernel.π (J'.map (homOfLE (show (⊥ : EInt) ≤ i from bot_le))) :=
  intervalQuotientNatTrans_π η _

/-- The bottom quotient comparison is natural in the original coefficient map. -/
@[reassoc]
theorem bottomQuotientIso_coefficient {J J' : EInt ⥤ CochainComplex C ℤ}
    (η : J ⟶ J') (hbot : IsZero (J.obj ⊥)) (hbot' : IsZero (J'.obj ⊥)) (i : EInt) :
    bottomQuotientCoefficientMap η i ≫ (bottomQuotientIso J' hbot' i).hom =
      (bottomQuotientIso J hbot i).hom ≫ η.app i := by
  apply (cancel_epi (cokernel.π (J.map (homOfLE (show (⊥ : EInt) ≤ i from bot_le))))).1
  calc
    _ = (η.app i ≫ cokernel.π
        (J'.map (homOfLE (show (⊥ : EInt) ≤ i from bot_le)))) ≫
          (bottomQuotientIso J' hbot' i).hom := by
      rw [← Category.assoc, bottomQuotientCoefficientMap_projection]
    _ = η.app i := by rw [Category.assoc, bottomQuotientIso_projection, Category.comp_id]
    _ = _ := by rw [← Category.assoc, bottomQuotientIso_projection, Category.id_comp]

/-- Cohomology of the bottom quotient comparison, obtained by the native cohomology functor. -/
def bottomCohomologyIso (J : EInt ⥤ CochainComplex C ℤ)
    (hbot : IsZero (J.obj ⊥)) (n : ℤ) (i : EInt) :
    (bottomQuotient J i).homology n ≅ (J.obj i).homology n :=
  (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).mapIso
    (bottomQuotientIso J hbot i)

/-- The earned bottom cohomology comparison retains the original finite-to-total map. -/
@[reassoc]
theorem bottomCohomologyIso_naturality (J : EInt ⥤ CochainComplex C ℤ)
    (hbot : IsZero (J.obj ⊥)) (n : ℤ) {i j : EInt} (f : i ⟶ j) :
    HomologicalComplex.homologyMap (bottomQuotientMap J f) n ≫
        (bottomCohomologyIso J hbot n j).hom =
      (bottomCohomologyIso J hbot n i).hom ≫ HomologicalComplex.homologyMap (J.map f) n := by
  change HomologicalComplex.homologyMap (bottomQuotientMap J f) n ≫
      HomologicalComplex.homologyMap (bottomQuotientIso J hbot j).hom n =
    HomologicalComplex.homologyMap (bottomQuotientIso J hbot i).hom n ≫
      HomologicalComplex.homologyMap (J.map f) n
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  exact congrArg (fun g => HomologicalComplex.homologyMap g n)
    (bottomQuotientIso_naturality J hbot f)

/-- The native endpoint abutment is total cohomology when the cochain bottom is zero. -/
def endpointCohomologyIso (J : EInt ⥤ CochainComplex C ℤ)
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f))
    (hbot : IsZero (J.obj ⊥)) (n : ℤ) :
    (ofMonicComplexDiagram J hJ).stableIntervalAbutment n ≅ (J.obj ⊤).homology n :=
  bottomCohomologyIso J hbot n ⊤

/-- The endpoint step inclusion becomes the literal cohomology map of the cochain cut. -/
@[reassoc]
theorem endpointStep_toTotal (J : EInt ⥤ CochainComplex C ℤ)
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f))
    (hbot : IsZero (J.obj ⊥)) (n a : ℤ) :
    (ofMonicComplexDiagram J hJ).stableIntervalStepToAbutment n (a : EInt) ≫
        (endpointCohomologyIso J hJ hbot n).hom =
      (bottomCohomologyIso J hbot n (a : EInt)).hom ≫ cohomologyToTotal J n a :=
  bottomCohomologyIso_naturality J hbot n
    (homOfLE (show (a : EInt) ≤ ⊤ from le_top))

/-- The native endpoint image is identified with the image in total cochain cohomology. -/
def endpointImageIso (J : EInt ⥤ CochainComplex C ℤ)
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f))
    (hbot : IsZero (J.obj ⊥)) (n a : ℤ) :
    (ofMonicComplexDiagram J hJ).stableIntervalStepImage n (a : EInt) ≅
      cohomologyImage J n a :=
  (Abelian.imageIsoImage
    ((ofMonicComplexDiagram J hJ).stableIntervalStepToAbutment n (a : EInt))).symm ≪≫
    imageIso _ _ (bottomCohomologyIso J hbot n (a : EInt))
      (endpointCohomologyIso J hJ hbot n) (endpointStep_toTotal J hJ hbot n a)

/-- The endpoint image comparison retains the literal total-cohomology inclusion. -/
@[reassoc (attr := simp)]
theorem endpointImageIso_inclusion (J : EInt ⥤ CochainComplex C ℤ)
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f))
    (hbot : IsZero (J.obj ⊥)) (n a : ℤ) :
    (endpointImageIso J hJ hbot n a).hom ≫ Abelian.image.ι (cohomologyToTotal J n a) =
      Limits.image.ι ((ofMonicComplexDiagram J hJ).stableIntervalStepToAbutment n (a : EInt)) ≫
        (endpointCohomologyIso J hJ hbot n).hom := by
  dsimp only [endpointImageIso, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, imageIso_inclusion, categoricalImageComparison_inclusion_assoc]

/-- Ordered endpoint images become the original ordered cohomology image inclusions. -/
@[reassoc]
theorem endpointImageIso_ordered (J : EInt ⥤ CochainComplex C ℤ)
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f))
    (hbot : IsZero (J.obj ⊥)) (n a b : ℤ) (hab : a ≤ b) :
    (ofMonicComplexDiagram J hJ).stableIntervalImageMap n
        (show (a : EInt) ≤ (b : EInt) by simpa using hab) ≫
        (endpointImageIso J hJ hbot n b).hom =
      (endpointImageIso J hJ hbot n a).hom ≫ cohomologyImageStep J n a b hab := by
  apply (cancel_mono (Abelian.image.ι (cohomologyToTotal J n b))).1
  rw [Category.assoc, endpointImageIso_inclusion, ← Category.assoc,
    CategoryTheory.Abelian.SpectralObject.stableIntervalImageMap_comp_ι, Category.assoc,
    cohomologyImageStep_inclusion, endpointImageIso_inclusion]

end HomologicalComplex.DGCochainPairing.Filtered
