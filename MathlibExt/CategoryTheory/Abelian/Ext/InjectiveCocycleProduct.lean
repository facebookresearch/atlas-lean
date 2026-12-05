/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Algebra.Homology.HomotopyCategory.HomComplexKInjectiveProduct
import MathlibExt.Algebra.Homology.HomComplex.CocycleBoundary

/-!
# Computing Ext products from injective-resolution cocycles

The quotient product is constructed before comparison with `Ext`. A K-injective target
earns the unique lift of the second class along the actual augmentation of the intermediate
injective resolution. Native `Ext.hom` then identifies this product with `Ext.comp` by
cancelling that augmentation and its inverse in the chosen derived category.

The raw Hom-complex classes live in the morphism universe `v`. The final Ext universe `w`
is independent. Only the usual `HasExt` assumption on the object category is used for the
final Ext chart; no smallness of all morphisms between resolution complexes is required.
-/

noncomputable section

open CategoryTheory CochainComplex HomComplex

universe u v w w'

namespace CochainComplex.HomComplex.Cocycle

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Any functor commuting with integer shifts maps the native product of cocycles to
the actual composition of their shifted morphisms. The shift-add order is the second
degree followed by the first degree. -/
theorem mappedShiftedHom_comp {D : Type*} [Category* D] [HasShift D ℤ]
    (F : CochainComplex C ℤ ⥤ D) [F.CommShift ℤ]
    {K L M : CochainComplex C ℤ} {a b c : ℤ}
    (x : Cocycle K L a) (y : Cocycle L M b) (h : a + b = c) :
    mappedShiftedHom F (x.comp y h) =
      ShiftedHom.comp (mappedShiftedHom F x) (mappedShiftedHom F y)
        (show b + a = c by omega) := by
  dsimp only [mappedShiftedHom]
  rw [← ShiftedHom.map_comp]
  congr 1
  simpa using (shiftedHomComp_equivHomShift_symm y (equivHomShift.symm x)
    (show b + a = c by omega)).symm

end CochainComplex.HomComplex.Cocycle

namespace CategoryTheory.InjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {X Y Z : C}

private theorem extHom_mk_eq [HasDerivedCategory C] (I : InjectiveResolution Y)
    {a : ℕ} (x : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex a) :
    (I.extEquivCohomologyClass.symm (CohomologyClass.mk x)).hom =
      Cocycle.mappedShiftedHom DerivedCategory.Q x ≫
        (inv (DerivedCategory.Q.map I.ι'))⟦(a : ℤ)⟧' := by
  rw [I.extEquivCohomologyClass_symm_mk_hom]
  simp only [DerivedCategory.singleFunctorIsoCompQ, Iso.refl_hom, NatTrans.id_app,
    Iso.refl_inv, Category.comp_id, ShiftedHom.mk₀_id_comp, ShiftedHom.comp_mk₀]
  simp only [Cocycle.mappedShiftedHom, Functor.map_comp, Functor.map_id,
    Category.comp_id]
  have hId :
      (𝟙 ((DerivedCategory.singleFunctor C 0).obj Y))⟦(a : ℤ)⟧' =
        𝟙 (((DerivedCategory.singleFunctor C 0).obj Y)⟦(a : ℤ)⟧) :=
    (shiftFunctor _ (a : ℤ)).map_id _
  rw [hId, Category.comp_id]

private theorem shiftedComp_cancel_intermediate
    {D : Type*} [Category* D] [HasShift D ℤ]
    {A B I J E : D} {a b c : ℤ}
    (f : ShiftedHom A I a) (g : ShiftedHom I J b)
    (u : B ⟶ I) [IsIso u] (v : E ⟶ J) [IsIso v] (h : b + a = c) :
    ShiftedHom.comp (f ≫ (inv u)⟦a⟧')
        (u ≫ g ≫ (inv v)⟦b⟧') h =
      ShiftedHom.comp f g h ≫ (inv v)⟦c⟧' := by
  dsimp only [ShiftedHom.comp]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc, IsIso.inv_hom_id, Functor.map_id, Category.id_comp]
  rw [← (shiftFunctorAdd' D b a c h).inv.naturality (inv v)]
  simp only [Functor.comp_map, Category.assoc]

/-- A native cocycle between the two actual injective resolutions composes with the
first cocycle as expected under the Ext chart. Its precomposition with the actual
intermediate augmentation represents the second Ext class. All comparison maps are
the native augmentation maps and their inverses. -/
theorem extEquivCohomologyClass_symm_mk_comp (IY : InjectiveResolution Y)
    (IZ : InjectiveResolution Z) {a b c : ℕ}
    (x : Cocycle ((CochainComplex.singleFunctor C 0).obj X) IY.cochainComplex a)
    (t : Cocycle IY.cochainComplex IZ.cochainComplex b) (h : a + b = c) :
    IZ.extEquivCohomologyClass.symm
        (CohomologyClass.mk (x.comp t (show (a : ℤ) + (b : ℤ) = c by omega))) =
      (IY.extEquivCohomologyClass.symm (CohomologyClass.mk x)).comp
        (IZ.extEquivCohomologyClass.symm (CohomologyClass.mk (t.precomp IY.ι'))) h := by
  letI := HasDerivedCategory.standard C
  apply CategoryTheory.Abelian.Ext.ext
  rw [CategoryTheory.Abelian.Ext.comp_hom, extHom_mk_eq, extHom_mk_eq, extHom_mk_eq,
    Cocycle.mappedShiftedHom_comp]
  have ht : Cocycle.mappedShiftedHom DerivedCategory.Q (t.precomp IY.ι') =
      DerivedCategory.Q.map IY.ι' ≫ Cocycle.mappedShiftedHom DerivedCategory.Q t := by
    simp only [Cocycle.mappedShiftedHom, ShiftedHom.map,
      Cocycle.equivHomShift_symm_precomp, Functor.map_comp, Category.assoc]
  rw [ht]
  simpa only [Category.assoc] using (shiftedComp_cancel_intermediate
    (Cocycle.mappedShiftedHom DerivedCategory.Q x)
    (Cocycle.mappedShiftedHom DerivedCategory.Q t)
    (DerivedCategory.Q.map IY.ι') (DerivedCategory.Q.map IZ.ι')
    (show (b : ℤ) + (a : ℤ) = c by omega)).symm

/-- The independently descended product with the KI-earned lift agrees with the native
Ext product. The Ext chart is used only after the raw quotient product and lifted class
have been constructed. No output isomorphism or intermediate small-Hom hypothesis is
an input to the statement. -/
theorem cohomologyClassProduct_ext (IY : InjectiveResolution Y)
    (IZ : InjectiveResolution Z) {a b c : ℕ}
    (σ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) IY.cochainComplex a)
    (τ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Y) IZ.cochainComplex b)
    (h : a + b = c) :
    IZ.extEquivCohomologyClass.symm
        (cohomologyClassProduct IY IZ σ τ (show (a : ℤ) + (b : ℤ) = c by omega)) =
      (IY.extEquivCohomologyClass.symm σ).comp (IZ.extEquivCohomologyClass.symm τ) h := by
  obtain ⟨x, rfl⟩ := CohomologyClass.mk_surjective σ
  let t := CohomologyClass.liftCocycleOfQuasiIso IY.ι' τ
  have hτ : CohomologyClass.mk (t.precomp IY.ι') = τ :=
    CohomologyClass.mk_precomp_liftCocycleOfQuasiIso IY.ι' τ
  have hp : cohomologyClassProduct IY IZ (CohomologyClass.mk x) τ
      (show (a : ℤ) + (b : ℤ) = c by omega) =
      CohomologyClass.mk (x.comp t (show (a : ℤ) + (b : ℤ) = c by omega)) :=
    cohomologyClassProduct_mk IY IZ x τ (by omega)
  rw [hp]
  calc
    IZ.extEquivCohomologyClass.symm (CohomologyClass.mk (x.comp t (by omega))) =
        (IY.extEquivCohomologyClass.symm (CohomologyClass.mk x)).comp
          (IZ.extEquivCohomologyClass.symm (CohomologyClass.mk (t.precomp IY.ι'))) h :=
      extEquivCohomologyClass_symm_mk_comp IY IZ x t h
    _ = (IY.extEquivCohomologyClass.symm (CohomologyClass.mk x)).comp
        (IZ.extEquivCohomologyClass.symm τ) h := by rw [hτ]

end CategoryTheory.InjectiveResolution

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [HasExt.{w} C] [HasExt.{w'} C] {X Y Z : C}

/-- Changing the shrink universe of Ext preserves its native composition. Both Ext
smallness assumptions concern the original object category. The proof uses one actual
standard derived category as a common intermediate, independently of `w` and `w'`. -/
theorem chgUniv_comp {a b c : ℕ} (α : Ext.{w} X Y a) (β : Ext.{w} Y Z b)
    (h : a + b = c) :
    Ext.chgUniv.{w'} (α.comp β h) =
      (Ext.chgUniv.{w'} α).comp (Ext.chgUniv.{w'} β) h := by
  letI := HasDerivedCategory.standard C
  apply Ext.ext
  change Ext.homEquiv (Ext.chgUniv.{w'} (α.comp β h)) =
    Ext.homEquiv ((Ext.chgUniv.{w'} α).comp (Ext.chgUniv.{w'} β) h)
  rw [Ext.homEquiv_chgUniv]
  change (α.comp β h).hom = ((Ext.chgUniv.{w'} α).comp (Ext.chgUniv.{w'} β) h).hom
  rw [Ext.comp_hom, Ext.comp_hom]
  simp only [Ext.hom, Ext.homEquiv_chgUniv]

end CategoryTheory.Abelian.Ext
