/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Injective.InverseTower
public import MathlibExt.Algebra.Homology.SequentialMilnorSplit
public import MathlibExt.CategoryTheory.Preadditive.LimitFunctor
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.Functor

/-!
# Right-derived sequential limits and the original difference cokernel

An injective resolution in the tower category is viewed through the native
complex-of-functors construction as a tower of coefficient complexes.
Injectivity earns split adjacent maps in every resolution degree, hence
epimorphy of the actual complex product difference. The canonical Milnor
sequence identifies its degree-one limit cohomology with the original
difference cokernel of the original tower. The right-derived functor is
computed using that same injective resolution.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CategoryTheory.InverseTower

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ C)]

abbrev resolutionTower {A : ℕᵒᵖ ⥤ C} (I : InjectiveResolution A) :
    ℕᵒᵖ ⥤ CochainComplex C ℕ := I.cocomplex.asFunctor

def resolutionTowerMap {A B : ℕᵒᵖ ⥤ C}
    {I : InjectiveResolution A} {J : InjectiveResolution B} (φ : I.cocomplex ⟶ J.cocomplex) :
    resolutionTower I ⟶ resolutionTower J :=
  (HomologicalComplex.complexOfFunctorsToFunctorToComplex).map φ

@[simp]
theorem resolutionTowerMap_app_f {A B : ℕᵒᵖ ⥤ C}
    {I : InjectiveResolution A} {J : InjectiveResolution B} (φ : I.cocomplex ⟶ J.cocomplex)
    (n : ℕᵒᵖ) (p : ℕ) : ((resolutionTowerMap φ).app n).f p = (φ.f p).app n := rfl

def resolutionUnitAt {A : ℕᵒᵖ ⥤ C} (I : InjectiveResolution A) (n : ℕᵒᵖ) :
    (CochainComplex.single₀ C).obj (A.obj n) ⟶ (resolutionTower I).obj n :=
  (((evaluation ℕᵒᵖ C).obj n).mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι

theorem resolutionUnitAt_quasiIso {A : ℕᵒᵖ ⥤ C} (I : InjectiveResolution A) (n : ℕᵒᵖ) :
    QuasiIso (resolutionUnitAt I n) := by
  change QuasiIso
    ((((evaluation ℕᵒᵖ C).obj n).mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι)
  infer_instance

@[reassoc]
theorem resolutionUnitAt_naturality {A : ℕᵒᵖ ⥤ C} (I : InjectiveResolution A)
    {n m : ℕᵒᵖ} (f : n ⟶ m) :
    (CochainComplex.single₀ C).map (A.map f) ≫ resolutionUnitAt I m =
      resolutionUnitAt I n ≫ (resolutionTower I).map f := by
  apply HomologicalComplex.from_single_hom_ext
  change A.map f ≫ (I.ι.f 0).app m = (I.ι.f 0).app n ≫ (I.cocomplex.X 0).map f
  exact (I.ι.f 0).naturality f

@[reassoc]
theorem resolutionUnitAt_map {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B)
    (I : InjectiveResolution A) (J : InjectiveResolution B) (φ : I.cocomplex ⟶ J.cocomplex)
    (hφ : I.ι.f 0 ≫ φ.f 0 = a ≫ J.ι.f 0) (n : ℕᵒᵖ) :
    resolutionUnitAt I n ≫ (resolutionTowerMap φ).app n =
      (CochainComplex.single₀ C).map (a.app n) ≫ resolutionUnitAt J n := by
  apply HomologicalComplex.from_single_hom_ext
  exact congrArg (fun f => f.app n) hφ

def resolutionHZeroIsoAt {A : ℕᵒᵖ ⥤ C} (I : InjectiveResolution A) (n : ℕᵒᵖ) :
    A.obj n ≅ ((resolutionTower I).obj n).homology 0 := by
  letI : QuasiIso (resolutionUnitAt I n) := resolutionUnitAt_quasiIso I n
  exact (singleObjHomologySelfIso (ComplexShape.up ℕ) 0 (A.obj n)).symm ≪≫
    isoOfQuasiIsoAt (resolutionUnitAt I n) 0

@[reassoc]
theorem resolutionHZeroIsoAt_naturality {A : ℕᵒᵖ ⥤ C} (I : InjectiveResolution A)
    {n m : ℕᵒᵖ} (f : n ⟶ m) :
    A.map f ≫ (resolutionHZeroIsoAt I m).hom =
      (resolutionHZeroIsoAt I n).hom ≫ homologyMap ((resolutionTower I).map f) 0 := by
  dsimp only [resolutionHZeroIsoAt, Iso.trans_hom, Iso.symm_hom, isoOfQuasiIsoAt]
  rw [← singleObjHomologySelfIso_inv_naturality_assoc,
    ← homologyMap_comp, resolutionUnitAt_naturality, homologyMap_comp]

def resolutionHZeroTowerIso {A : ℕᵒᵖ ⥤ C} (I : InjectiveResolution A) :
    A ≅ sequentialHomologyTower (resolutionTower I) 0 :=
  NatIso.ofComponents (resolutionHZeroIsoAt I) (fun f => resolutionHZeroIsoAt_naturality I f)

@[reassoc]
theorem resolutionHZeroTowerIso_naturality {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B)
    (I : InjectiveResolution A) (J : InjectiveResolution B) (φ : I.cocomplex ⟶ J.cocomplex)
    (hφ : I.ι.f 0 ≫ φ.f 0 = a ≫ J.ι.f 0) :
    a ≫ (resolutionHZeroTowerIso J).hom =
      (resolutionHZeroTowerIso I).hom ≫ sequentialHomologyTowerMap (resolutionTowerMap φ) 0 := by
  ext n
  dsimp only [resolutionHZeroTowerIso, NatIso.ofComponents_hom_app, NatTrans.comp_app,
    resolutionHZeroIsoAt, Iso.trans_hom, Iso.symm_hom, isoOfQuasiIsoAt]
  rw [← singleObjHomologySelfIso_inv_naturality_assoc,
    ← homologyMap_comp, ← resolutionUnitAt_map a I J φ hφ n, homologyMap_comp]

@[reassoc]
theorem resolutionHZeroTowerIso_inv_naturality {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B)
    (I : InjectiveResolution A) (J : InjectiveResolution B) (φ : I.cocomplex ⟶ J.cocomplex)
    (hφ : I.ι.f 0 ≫ φ.f 0 = a ≫ J.ι.f 0) :
    sequentialHomologyTowerMap (resolutionTowerMap φ) 0 ≫ (resolutionHZeroTowerIso J).inv =
      (resolutionHZeroTowerIso I).inv ≫ a := by
  rw [← cancel_mono (resolutionHZeroTowerIso J).hom]
  simp only [Category.assoc, resolutionHZeroTowerIso_naturality a I J φ hφ,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

@[reassoc]
theorem resolutionHZeroTowerIso_limOne_naturality {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B)
    (I : InjectiveResolution A) (J : InjectiveResolution B) (φ : I.cocomplex ⟶ J.cocomplex)
    (hφ : I.ι.f 0 ≫ φ.f 0 = a ≫ J.ι.f 0) :
    sequentialLimOneMap (sequentialHomologyTowerMap (resolutionTowerMap φ) 0) ≫
        sequentialLimOneMap (resolutionHZeroTowerIso J).inv =
      sequentialLimOneMap (resolutionHZeroTowerIso I).inv ≫ sequentialLimOneMap a := by
  rw [← sequentialLimOneMap_comp, resolutionHZeroTowerIso_inv_naturality a I J φ hφ,
    sequentialLimOneMap_comp]

theorem resolutionPositiveHomology_isZero {A : ℕᵒᵖ ⥤ C}
    (I : InjectiveResolution A) (n : ℕᵒᵖ) (p : ℕ) :
    IsZero (((resolutionTower I).obj n).homology (p + 1)) := by
  letI : QuasiIso (resolutionUnitAt I n) := resolutionUnitAt_quasiIso I n
  rw [← exactAt_iff_isZero_homology]
  exact (quasiIsoAt_iff_exactAt (resolutionUnitAt I n) (p + 1)
    (CochainComplex.exactAt_succ_single_obj _ _)).mp inferInstance

def resolutionDegreeSections {A : ℕᵒᵖ ⥤ C} (I : InjectiveResolution A) :
    SequentialDegreeSections (resolutionTower I) :=
  fun p n => (injectiveSplitTransition (I.cocomplex.X p) (I.injective p) n).section_

theorem resolutionDegreeSections_id {A : ℕᵒᵖ ⥤ C} (I : InjectiveResolution A) (p n : ℕ) :
    resolutionDegreeSections I p n ≫
      ((resolutionTower I).map (homOfLE (Nat.le_succ n)).op).f p = 𝟙 _ :=
  (injectiveSplitTransition (I.cocomplex.X p) (I.injective p) n).id

theorem resolutionDifference_epi {A : ℕᵒᵖ ⥤ C} (I : InjectiveResolution A) :
    Epi (sequentialDifference (resolutionTower I)) :=
  epi_sequentialDifference_of_degree_sections (resolutionTower I)
    (resolutionDegreeSections I) (resolutionDegreeSections_id I)

def resolutionMilnor {A : ℕᵒᵖ ⥤ C} (I : InjectiveResolution A) : ShortComplex C :=
  sequentialMilnorShortComplex (resolutionTower I) (resolutionDifference_epi I) 0 1 (by rfl)

theorem resolutionMilnor_shortExact {A : ℕᵒᵖ ⥤ C} (I : InjectiveResolution A) :
    (resolutionMilnor I).ShortExact :=
  sequentialMilnorShortComplex_shortExact (resolutionTower I)
    (resolutionDifference_epi I) 0 1 (by rfl)

theorem resolutionMilnor_right_isZero {A : ℕᵒᵖ ⥤ C} (I : InjectiveResolution A) :
    IsZero (resolutionMilnor I).X₃ := by
  change IsZero (limit (sequentialHomologyTower (resolutionTower I) 1))
  apply (limit.isLimit _).isZero_pt
  apply Functor.isZero
  intro n
  exact resolutionPositiveHomology_isZero I n 0

instance resolutionMilnor_left_isIso {A : ℕᵒᵖ ⥤ C} (I : InjectiveResolution A) :
    IsIso (resolutionMilnor I).f :=
  (resolutionMilnor_shortExact I).isIso_f_iff.mpr (resolutionMilnor_right_isZero I)

/-- The canonical limit complex is the native degreewise limit of the
same coefficient complexes; the comparison retains its original cone. -/
def resolutionLimitIso {A : ℕᵒᵖ ⥤ C} (I : InjectiveResolution A) :
    limit (resolutionTower I) ≅
      ((lim (J := ℕᵒᵖ) (C := C)).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex :=
  limit.isoLimitCone
    ⟨coneOfHasLimitEval (resolutionTower I), isLimitConeOfHasLimitEval (resolutionTower I)⟩

@[reassoc]
theorem resolutionLimitIso_projection {A : ℕᵒᵖ ⥤ C} (I : InjectiveResolution A)
    (p : ℕ) (n : ℕᵒᵖ) :
    (resolutionLimitIso I).hom.f p ≫ limit.π (I.cocomplex.X p) n =
      (limit.π (resolutionTower I) n).f p := by
  exact congrArg (fun f => f.f p)
    (limit.isoLimitCone_hom_π
      ⟨coneOfHasLimitEval (resolutionTower I), isLimitConeOfHasLimitEval (resolutionTower I)⟩ n)

@[reassoc]
theorem resolutionLimitIso_naturality {A B : ℕᵒᵖ ⥤ C}
    (I : InjectiveResolution A) (J : InjectiveResolution B) (φ : I.cocomplex ⟶ J.cocomplex) :
    limMap (resolutionTowerMap φ) ≫ (resolutionLimitIso J).hom =
      (resolutionLimitIso I).hom ≫
        ((lim (J := ℕᵒᵖ) (C := C)).mapHomologicalComplex (ComplexShape.up ℕ)).map φ := by
  ext p
  apply limit.hom_ext
  intro n
  calc
    (limMap (resolutionTowerMap φ)).f p ≫ (resolutionLimitIso J).hom.f p ≫
        limit.π (J.cocomplex.X p) n =
      (limMap (resolutionTowerMap φ)).f p ≫ (limit.π (resolutionTower J) n).f p := by
        rw [resolutionLimitIso_projection]
    _ = (limit.π (resolutionTower I) n).f p ≫ (φ.f p).app n := by
      exact congrArg (fun f => f.f p) (limMap_π (resolutionTowerMap φ) n)
    _ = (resolutionLimitIso I).hom.f p ≫ limit.π (I.cocomplex.X p) n ≫ (φ.f p).app n := by
      rw [resolutionLimitIso_projection]
    _ = (resolutionLimitIso I).hom.f p ≫ limMap (φ.f p) ≫ limit.π (J.cocomplex.X p) n := by
      rw [limMap_π]

@[reassoc]
theorem resolutionLimitIso_inv_naturality {A B : ℕᵒᵖ ⥤ C}
    (I : InjectiveResolution A) (J : InjectiveResolution B) (φ : I.cocomplex ⟶ J.cocomplex) :
    (resolutionLimitIso I).inv ≫ limMap (resolutionTowerMap φ) =
      ((lim (J := ℕᵒᵖ) (C := C)).mapHomologicalComplex (ComplexShape.up ℕ)).map φ ≫
        (resolutionLimitIso J).inv := by
  rw [← cancel_mono (resolutionLimitIso J).hom]
  simp only [Category.assoc, resolutionLimitIso_naturality, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

@[reassoc]
theorem resolutionLimitIso_homology_naturality {A B : ℕᵒᵖ ⥤ C}
    (I : InjectiveResolution A) (J : InjectiveResolution B) (φ : I.cocomplex ⟶ J.cocomplex) :
    homologyMap (((lim (J := ℕᵒᵖ) (C := C)).mapHomologicalComplex (ComplexShape.up ℕ)).map φ) 1 ≫
        homologyMap (resolutionLimitIso J).inv 1 =
      homologyMap (resolutionLimitIso I).inv 1 ≫
        homologyMap (limMap (resolutionTowerMap φ)) 1 := by
  rw [← homologyMap_comp, ← resolutionLimitIso_inv_naturality, homologyMap_comp]

@[reassoc]
theorem resolutionMilnor_f_naturality {A B : ℕᵒᵖ ⥤ C}
    (I : InjectiveResolution A) (J : InjectiveResolution B) (φ : I.cocomplex ⟶ J.cocomplex) :
    sequentialLimOneMap (sequentialHomologyTowerMap (resolutionTowerMap φ) 0) ≫
        (resolutionMilnor J).f =
      (resolutionMilnor I).f ≫ homologyMap (limMap (resolutionTowerMap φ)) 1 :=
  sequentialMilnorInjection_naturality (resolutionDifference_epi I) (resolutionDifference_epi J)
    (resolutionTowerMap φ) 0 1 (by rfl)

@[reassoc]
theorem resolutionMilnor_inv_naturality {A B : ℕᵒᵖ ⥤ C}
    (I : InjectiveResolution A) (J : InjectiveResolution B) (φ : I.cocomplex ⟶ J.cocomplex) :
    homologyMap (limMap (resolutionTowerMap φ)) 1 ≫ inv (resolutionMilnor J).f =
      inv (resolutionMilnor I).f ≫
        sequentialLimOneMap (sequentialHomologyTowerMap (resolutionTowerMap φ) 0) := by
  rw [← cancel_mono (resolutionMilnor J).f]
  simp only [Category.assoc, resolutionMilnor_f_naturality, IsIso.inv_hom_id_assoc,
    IsIso.inv_hom_id, Category.comp_id]

/-- This comparison is derived from the actual injective resolution,
the actual product-difference Milnor sequence and the original H⁰ unit. -/
def rightDerivedOneIsoDifferenceCokernel {A : ℕᵒᵖ ⥤ C} (I : InjectiveResolution A) :
    ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).obj A ≅ sequentialLimOne A :=
  I.isoRightDerivedObj (lim (J := ℕᵒᵖ) (C := C)) 1 ≪≫
    (homologyFunctor C (ComplexShape.up ℕ) 1).mapIso (resolutionLimitIso I).symm ≪≫
      (asIso (resolutionMilnor I).f).symm ≪≫
        (sequentialLimOneFunctor (C := C)).mapIso (resolutionHZeroTowerIso I).symm

@[reassoc]
theorem rightDerivedOneIsoDifferenceCokernel_naturality {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B)
    (I : InjectiveResolution A) (J : InjectiveResolution B) (φ : I.cocomplex ⟶ J.cocomplex)
    (hφ : I.ι.f 0 ≫ φ.f 0 = a ≫ J.ι.f 0) :
    ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map a ≫
        (rightDerivedOneIsoDifferenceCokernel J).hom =
      (rightDerivedOneIsoDifferenceCokernel I).hom ≫ sequentialLimOneMap a := by
  dsimp only [rightDerivedOneIsoDifferenceCokernel, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, asIso_inv, sequentialLimOneFunctor_map]
  rw [InjectiveResolution.isoRightDerivedObj_hom_naturality_assoc a I J φ hφ,
    resolutionLimitIso_homology_naturality_assoc,
    resolutionMilnor_inv_naturality_assoc,
    resolutionHZeroTowerIso_limOne_naturality a I J φ hφ]

end CategoryTheory.InverseTower

namespace CategoryTheory.Limits

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ C)]

/-- The first right-derived limit is the cokernel of the original product
difference. Its construction uses a real injective resolution, not a
renaming of the difference cokernel. -/
def sequentialLimOneIsoRightDerived (A : ℕᵒᵖ ⥤ C) :
    ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).obj A ≅ sequentialLimOne A :=
  InverseTower.rightDerivedOneIsoDifferenceCokernel (injectiveResolution A)

@[reassoc]
theorem sequentialLimOneIsoRightDerived_naturality {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B) :
    ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map a ≫
        (sequentialLimOneIsoRightDerived B).hom =
      (sequentialLimOneIsoRightDerived A).hom ≫ sequentialLimOneMap a :=
  InverseTower.rightDerivedOneIsoDifferenceCokernel_naturality a
    (injectiveResolution A) (injectiveResolution B)
    (InjectiveResolution.desc a _ _) (by simp)

/-- Coefficient-natural identification with the actual first right-derived limit. -/
def sequentialLimOneRightDerivedNatIso :
    (lim (J := ℕᵒᵖ) (C := C)).rightDerived 1 ≅ sequentialLimOneFunctor :=
  NatIso.ofComponents sequentialLimOneIsoRightDerived
    (fun a => sequentialLimOneIsoRightDerived_naturality a)

@[reassoc]
theorem sequentialLimOneIsoRightDerived_inv_naturality {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B) :
    sequentialLimOneMap a ≫ (sequentialLimOneIsoRightDerived B).inv =
      (sequentialLimOneIsoRightDerived A).inv ≫
        ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map a := by
  rw [← cancel_mono (sequentialLimOneIsoRightDerived B).hom]
  simp only [Category.assoc, sequentialLimOneIsoRightDerived_naturality,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The canonical quotient to the actual first right-derived limit. -/
def sequentialRightDerivedOneπ (A : ℕᵒᵖ ⥤ C) :
    sequentialProduct A ⟶ ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).obj A :=
  sequentialLimOneπ A ≫ (sequentialLimOneIsoRightDerived A).inv

@[reassoc, simp]
theorem sequentialDifference_rightDerivedOneπ_zero (A : ℕᵒᵖ ⥤ C) :
    sequentialDifference A ≫ sequentialRightDerivedOneπ A = 0 := by
  simp [sequentialRightDerivedOneπ, Category.assoc]

instance sequentialRightDerivedOneπ_epi (A : ℕᵒᵖ ⥤ C) :
    Epi (sequentialRightDerivedOneπ A) := by
  dsimp only [sequentialRightDerivedOneπ]
  infer_instance

@[reassoc]
theorem sequentialRightDerivedOneπ_naturality {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B) :
    sequentialProductMap a ≫ sequentialRightDerivedOneπ B =
      sequentialRightDerivedOneπ A ≫
        ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map a := by
  dsimp only [sequentialRightDerivedOneπ]
  rw [← sequentialLimOneπ_comp_map_assoc, Category.assoc,
    sequentialLimOneIsoRightDerived_inv_naturality]

/-- The actual derived quotient is a cokernel of the original difference. -/
def sequentialRightDerivedOneπ_isCokernel (A : ℕᵒᵖ ⥤ C) :
    IsColimit (CokernelCofork.ofπ (sequentialRightDerivedOneπ A)
      (sequentialDifference_rightDerivedOneπ_zero A)) := by
  refine Cofork.IsColimit.mk _ (fun s => (sequentialLimOneIsoRightDerived A).hom ≫
    cokernel.desc (sequentialDifference A) s.π (CokernelCofork.condition s)) ?_ ?_
  · intro s
    simp [sequentialRightDerivedOneπ, Category.assoc, sequentialLimOneπ]
  · intro s m hm
    apply (cancel_epi (sequentialRightDerivedOneπ A)).mp
    simpa [sequentialRightDerivedOneπ, Category.assoc, sequentialLimOneπ] using hm

def sequentialRightDerivedOneShortComplex (A : ℕᵒᵖ ⥤ C) : ShortComplex C :=
  ShortComplex.mk (sequentialDifference A) (sequentialRightDerivedOneπ A)
    (sequentialDifference_rightDerivedOneπ_zero A)

theorem sequentialRightDerivedOneShortComplex_exact (A : ℕᵒᵖ ⥤ C) :
    (sequentialRightDerivedOneShortComplex A).Exact :=
  ShortComplex.exact_of_g_is_cokernel _ (sequentialRightDerivedOneπ_isCokernel A)

/-- Coefficient maps act through the same original products and actual
right-derived functor, with both defining squares retained. -/
def sequentialRightDerivedOneShortComplexMap {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B) :
    sequentialRightDerivedOneShortComplex A ⟶ sequentialRightDerivedOneShortComplex B where
  τ₁ := sequentialProductMap a
  τ₂ := sequentialProductMap a
  τ₃ := ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map a
  comm₁₂ := sequentialDifference_naturality a
  comm₂₃ := sequentialRightDerivedOneπ_naturality a

end CategoryTheory.Limits
