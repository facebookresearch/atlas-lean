/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.Single
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import MathlibExt.Algebra.Homology.FiniteSupportConeAugmentation
import MathlibExt.Algebra.Homology.RootAdjoinedUnderCokernelColimits
import MathlibExt.CategoryTheory.ExactCategory.KernelOfEpiLift
meta import Lean.Elab.Tactic.Omega
meta import Mathlib.Tactic.Abel

/-!
# Nonzero cone and fixed-source cokernel colimit coordinates

A rational shifted-source generator tests the actual nonzero homotopy term in mapped
augmentation. Integer arrows times two and times three test their actual root-adjoined
cokernel colimit legs, with independent quotient generators detected as three and two
modulo six.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace AugmentedRegradingColimitValueClients.MappedCone

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q : C := ModuleCat.of ℚ ℚ
private abbrev up := ComplexShape.up ℤ
private abbrev F : CochainComplex C ℤ := (HomologicalComplex.single C up 1).obj Q
private abbrev G : CochainComplex C ℤ := 0
private abbrev T : CochainComplex C ℤ := (HomologicalComplex.single C up 0).obj Q
private abbrev i : C ⥤ C := 𝟭 C
private abbrev mapComplex := i.mapHomologicalComplex up
private abbrev MF := mapComplex.obj F
private abbrev MG := mapComplex.obj G
private abbrev φ : F ⟶ G := 0
private abbrev β : MG ⟶ T := 0
private abbrev eF : F.X 1 ≅ Q := HomologicalComplex.singleObjXSelf up 1 Q
private abbrev eT : T.X 0 ≅ Q := HomologicalComplex.singleObjXSelf up 0 Q

private lemma source_d_zero (a b : ℤ) : F.d a b = 0 :=
  HomologicalComplex.single_obj_d up 1 Q a b
private lemma target_d_zero (a b : ℤ) : T.d a b = 0 :=
  HomologicalComplex.single_obj_d up 0 Q a b

private def hComponent (a b : ℤ) : MF.X a ⟶ T.X b := by
  by_cases ha : a = 1
  · subst a
    by_cases hb : b = 0
    · subst b
      exact eF.hom ≫ eT.inv
    · exact 0
  · exact 0

private def h : Homotopy (mapComplex.map φ ≫ β) 0 where
  hom := hComponent
  zero a b hab := by
    by_cases ha : a = 1
    · subst a
      by_cases hb : b = 0
      · subst b
        exact (hab (by rfl)).elim
      · simp [hComponent, hb]
    · simp [hComponent, ha]
  comm a := by
    have hf : (mapComplex.map φ ≫ β).f a = 0 := by
      rw [HomologicalComplex.comp_f]
      exact comp_zero
    have hz : (0 : MF ⟶ T).f a = 0 := rfl
    have hMF : MF.d a (up.next a) = 0 := by
      change i.map (F.d a (up.next a)) = 0
      rw [source_d_zero, Functor.map_zero]
    change (mapComplex.map φ ≫ β).f a =
      MF.d a (up.next a) ≫ hComponent (up.next a) a +
        hComponent a (up.prev a) ≫ T.d (up.prev a) a + (0 : MF ⟶ T).f a
    simp only [hf, hz, hMF, target_d_zero, zero_comp, comp_zero, zero_add, add_zero]

private lemma h10 : h.hom 1 0 = eF.hom ≫ eT.inv := by
  simp [h, hComponent]

private abbrev cone := CochainComplex.mappingCone φ
private abbrev mappedCone := mapComplex.obj cone
private abbrev augmentation := CochainComplex.mappingCone.mappedAugmentation φ i β h

private def rawInput : Q ⟶ mappedCone.X 0 :=
  eF.inv ≫ i.map ((CochainComplex.mappingCone.inl φ).v 1 0 (by norm_num))

private lemma actual_augmentation_component :
    rawInput ≫ augmentation.f 0 ≫ eT.hom = 𝟙 Q := by
  let p : mappedCone.X 0 ⟶ MF.X 1 :=
    i.map ((CochainComplex.mappingCone.fst φ).1.v 0 1 rfl)
  let q : mappedCone.X 0 ⟶ MG.X 0 :=
    i.map ((CochainComplex.mappingCone.snd φ).v 0 0 (add_zero 0))
  have ha : augmentation.f 0 = p ≫ h.hom 1 0 + q ≫ β.f 0 :=
    CochainComplex.mappingCone.mappedAugmentation_f φ i β h 0
  have hz : q ≫ β.f 0 = 0 := comp_zero
  have hc : augmentation.f 0 = p ≫ (eF.hom ≫ eT.inv) :=
    ha.trans ((congrArg (fun f => p ≫ h.hom 1 0 + f) hz).trans
      ((add_zero (p ≫ h.hom 1 0)).trans
        (congrArg (fun f => p ≫ f) h10)))
  have hp : rawInput ≫ p = eF.inv := by
    let l : F.X 1 ⟶ mappedCone.X 0 :=
      i.map ((CochainComplex.mappingCone.inl φ).v 1 0 (by norm_num))
    have hlp : l ≫ p = 𝟙 (F.X 1) :=
      CochainComplex.mappingCone.inl_v_fst_v φ 1 0 rfl
    change (eF.inv ≫ l) ≫ p = eF.inv
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun f => eF.inv ≫ f) hlp).trans (Category.comp_id _))
  calc
    _ = rawInput ≫ (p ≫ (eF.hom ≫ eT.inv)) ≫ eT.hom :=
      congrArg (fun f => rawInput ≫ f ≫ eT.hom) hc
    _ = (rawInput ≫ p) ≫ eF.hom ≫ eT.inv ≫ eT.hom := by
      simp only [Category.assoc]
    _ = eF.inv ≫ eF.hom ≫ eT.inv ≫ eT.hom :=
      congrArg (fun f => f ≫ eF.hom ≫ eT.inv ≫ eT.hom) hp
    _ = 𝟙 Q := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

/-- The homotopy component itself has coefficient one and is nonzero. -/
example : (eF.inv ≫ h.hom 1 0 ≫ eT.hom).hom (1 : ℚ) = 1 ∧ h.hom 1 0 ≠ 0 := by
  have hv : (eF.inv ≫ h.hom 1 0 ≫ eT.hom).hom (1 : ℚ) = 1 := by
    rw [h10]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    rfl
  refine ⟨hv, ?_⟩
  intro hz
  rw [hz, zero_comp, comp_zero] at hv
  change (0 : ℚ) = 1 at hv
  exact zero_ne_one hv

/-- The actual mapped augmentation retains the raw shifted-source generator and is nonzero. -/
example : (rawInput ≫ augmentation.f 0 ≫ eT.hom).hom (1 : ℚ) = 1 ∧
    augmentation.f 0 ≠ 0 := by
  have hv := ConcreteCategory.congr_hom actual_augmentation_component (1 : ℚ)
  refine ⟨hv, ?_⟩
  intro hz
  rw [hz, zero_comp, comp_zero] at hv
  change (0 : ℚ) = 1 at hv
  exact zero_ne_one hv

end AugmentedRegradingColimitValueClients.MappedCone

end

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped ZeroObject

namespace AugmentedRegradingColimitValueClients.FixedSourceTwoThree

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev N6 : C := ModuleCat.of ℤ (ZMod 6)

private abbrev I : ChainComplex C ℤ where
  X i := if i = 0 then Z else 0
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private abbrev sixComplex : ChainComplex C ℤ where
  X i := if i = 0 then N6 else 0
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private def scale (n : ℤ) : I ⟶ I := n • 𝟙 I

private lemma scale_comp {X : ChainComplex C ℤ} (n : ℤ) (f : I ⟶ X) :
    scale n ≫ f = n • f := by
  simp only [scale, Preadditive.zsmul_comp, Category.id_comp]

private lemma scale_comp_scale (n m : ℤ) : scale n ≫ scale m = scale (n * m) := by
  simp only [scale, Preadditive.zsmul_comp, Category.id_comp, smul_smul]

private lemma scale_f_zero (n : ℤ) : (scale n).f 0 = n • 𝟙 Z := by
  change (HomologicalComplex.eval C (.down ℤ) 0).map (n • 𝟙 I) = n • 𝟙 Z
  rw [CategoryTheory.Functor.map_zsmul, CategoryTheory.Functor.map_id]
  rfl

private lemma scale_zero_apply (n x : ℤ) : ((scale n).f 0).hom x = n * x := by
  have h := congrArg (fun f : Z ⟶ Z => f.hom x) (scale_f_zero n)
  simpa only [ModuleCat.hom_zsmul, LinearMap.smul_apply, ModuleCat.hom_id,
    LinearMap.id_apply, smul_eq_mul] using h

private lemma I_isZero_X (i : ℤ) (hi : i ≠ 0) : IsZero (I.X i) := by
  change IsZero (if i = 0 then Z else (0 : C))
  rw [if_neg hi]
  exact isZero_zero C

private abbrev supported (n : ℤ) : (underCokernelNonnegativeProperty I).FullSubcategory :=
  ⟨Under.mk (scale n), by
    intro i hi
    change IsZero ((cokernel (scale n)).X i)
    exact IsZero.of_epi ((cokernel.π (scale n)).f i) (I_isZero_X i (by omega))⟩

private def leg2 : supported 2 ⟶ supported 6 :=
  ObjectProperty.homMk (Under.homMk (scale 3) (by
    change scale 2 ≫ scale 3 = scale 6
    simpa only [show (2 : ℤ) * 3 = 6 from by decide] using scale_comp_scale 2 3))

private def leg3 : supported 3 ⟶ supported 6 :=
  ObjectProperty.homMk (Under.homMk (scale 2) (by
    change scale 3 ≫ scale 2 = scale 6
    simpa only [show (3 : ℤ) * 2 = 6 from by decide] using scale_comp_scale 3 2))

private def underDesc {T : Under I} (f : (supported 2).obj ⟶ T)
    (g : (supported 3).obj ⟶ T) : (supported 6).obj ⟶ T :=
  Under.homMk ((f.right : I ⟶ T.right) - (g.right : I ⟶ T.right)) (by
    have hf : (2 : ℤ) • (f.right : I ⟶ T.right) = T.hom :=
      (scale_comp 2 (f.right : I ⟶ T.right)).symm.trans (Under.w f)
    have hg : (3 : ℤ) • (g.right : I ⟶ T.right) = T.hom :=
      (scale_comp 3 (g.right : I ⟶ T.right)).symm.trans (Under.w g)
    have h6f : (6 : ℤ) • (f.right : I ⟶ T.right) = (3 : ℤ) • T.hom := by
      simpa only [smul_smul, show (3 : ℤ) * 2 = 6 from by decide] using
        congrArg (fun z => (3 : ℤ) • z) hf
    have h6g : (6 : ℤ) • (g.right : I ⟶ T.right) = (2 : ℤ) • T.hom := by
      simpa only [smul_smul, show (2 : ℤ) * 3 = 6 from by decide] using
        congrArg (fun z => (2 : ℤ) • z) hg
    change scale 6 ≫ ((f.right : I ⟶ T.right) - (g.right : I ⟶ T.right)) = T.hom
    simp only [Preadditive.comp_sub, scale_comp]
    rw [h6f, h6g]
    abel)

private lemma leg2_desc {T : Under I} (f : (supported 2).obj ⟶ T)
    (g : (supported 3).obj ⟶ T) : leg2.hom ≫ underDesc f g = f := by
  apply Under.UnderMorphism.ext
  change scale 3 ≫ ((f.right : I ⟶ T.right) - (g.right : I ⟶ T.right)) = (f.right : I ⟶ T.right)
  have h : (3 : ℤ) • (g.right : I ⟶ T.right) = (2 : ℤ) • (f.right : I ⟶ T.right) :=
    ((scale_comp 3 (g.right : I ⟶ T.right)).symm.trans (Under.w g)).trans
      ((scale_comp 2 (f.right : I ⟶ T.right)).symm.trans (Under.w f)).symm
  simp only [Preadditive.comp_sub, scale_comp]
  rw [h]
  abel

private lemma leg3_desc {T : Under I} (f : (supported 2).obj ⟶ T)
    (g : (supported 3).obj ⟶ T) : leg3.hom ≫ underDesc f g = g := by
  apply Under.UnderMorphism.ext
  change scale 2 ≫ ((f.right : I ⟶ T.right) - (g.right : I ⟶ T.right)) = (g.right : I ⟶ T.right)
  have h : (2 : ℤ) • (f.right : I ⟶ T.right) = (3 : ℤ) • (g.right : I ⟶ T.right) :=
    ((scale_comp 2 (f.right : I ⟶ T.right)).symm.trans (Under.w f)).trans
      ((scale_comp 3 (g.right : I ⟶ T.right)).symm.trans (Under.w g)).symm
  simp only [Preadditive.comp_sub, scale_comp]
  rw [h]
  abel

private lemma underDesc_unique {T : Under I} (f : (supported 2).obj ⟶ T)
    (g : (supported 3).obj ⟶ T) (m : (supported 6).obj ⟶ T)
    (h2 : leg2.hom ≫ m = f) (h3 : leg3.hom ≫ m = g) : m = underDesc f g := by
  apply Under.UnderMorphism.ext
  change (m.right : I ⟶ T.right) = (f.right : I ⟶ T.right) - (g.right : I ⟶ T.right)
  have hf := congrArg (fun z : (supported 2).obj ⟶ T => z.right) h2
  have hg := congrArg (fun z : (supported 3).obj ⟶ T => z.right) h3
  change scale 3 ≫ (m.right : I ⟶ T.right) = (f.right : I ⟶ T.right) at hf
  change scale 2 ≫ (m.right : I ⟶ T.right) = (g.right : I ⟶ T.right) at hg
  rw [scale_comp] at hf hg
  calc
    (m.right : I ⟶ T.right) =
        (3 : ℤ) • (m.right : I ⟶ T.right) - (2 : ℤ) • (m.right : I ⟶ T.right) := by abel
    _ = (f.right : I ⟶ T.right) - (g.right : I ⟶ T.right) := by rw [hf, hg]

private abbrev D := pair (supported 2) (supported 3)
private abbrev inclusion := (underCokernelNonnegativeProperty I).ι
private abbrev cofan := BinaryCofan.mk leg2 leg3
private abbrev underCocone : Cocone (D ⋙ inclusion) := inclusion.mapCocone cofan

private def fullDesc {T : (underCokernelNonnegativeProperty I).FullSubcategory}
    (f : supported 2 ⟶ T) (g : supported 3 ⟶ T) : supported 6 ⟶ T :=
  ObjectProperty.homMk (underDesc f.hom g.hom)

private lemma fullDesc_left {T : (underCokernelNonnegativeProperty I).FullSubcategory}
    (f : supported 2 ⟶ T) (g : supported 3 ⟶ T) : leg2 ≫ fullDesc f g = f := by
  apply ObjectProperty.hom_ext (underCokernelNonnegativeProperty I)
  exact leg2_desc f.hom g.hom

private lemma fullDesc_right {T : (underCokernelNonnegativeProperty I).FullSubcategory}
    (f : supported 2 ⟶ T) (g : supported 3 ⟶ T) : leg3 ≫ fullDesc f g = g := by
  apply ObjectProperty.hom_ext (underCokernelNonnegativeProperty I)
  exact leg3_desc f.hom g.hom

private lemma fullDesc_unique {T : (underCokernelNonnegativeProperty I).FullSubcategory}
    (f : supported 2 ⟶ T) (g : supported 3 ⟶ T) (m : supported 6 ⟶ T)
    (h2 : leg2 ≫ m = f) (h3 : leg3 ≫ m = g) : m = fullDesc f g := by
  apply ObjectProperty.hom_ext (underCokernelNonnegativeProperty I)
  exact underDesc_unique f.hom g.hom m.hom
    (congrArg (fun z : supported 2 ⟶ T => z.hom) h2)
    (congrArg (fun z : supported 3 ⟶ T => z.hom) h3)

private def fullColimit : IsColimit cofan :=
  BinaryCofan.IsColimit.mk _ (fun f g => fullDesc f g)
    (fun f g => fullDesc_left f g) (fun f g => fullDesc_right f g)
    (fun f g m h2 h3 => fullDesc_unique f g m h2 h3)

private def underColimit : IsColimit underCocone := by
  letI : CreatesColimit D inclusion := createsColimitFullSubcategoryInclusion D
    ((underCokernelNonnegativeProperty I).prop_colimit (D ⋙ inclusion)
      (fun j => (D.obj j).property))
  letI : PreservesColimit D inclusion :=
    preservesColimit_of_createsColimit_and_hasColimit D inclusion
  exact isColimitOfPreserves inclusion fullColimit

private abbrev rootCocone : Cocone (rootAdjoinedUnderCokernelDiagram I D) :=
  WithInitial.coconeEquiv.functor.obj underCocone

private def rootColimit : IsColimit rootCocone :=
  (WithInitial.isColimitEquiv (t := underCocone)).symm underColimit

private abbrev supportedCocone := rootAdjoinedUnderCokernelCocone I rootColimit
private abbrev reducedCocone := (underCokernel I).mapCocone
  (inclusion.mapCocone supportedCocone)

private def reducedColimit : IsColimit reducedCocone :=
  isColimitRootAdjoinedUnderCokernelReduction I rootColimit

private abbrev alpha : I ⟶ I := rootCocone.ι.app WithInitial.star

private lemma alpha_eq_scale : alpha = scale 6 := by
  simp only [alpha, rootCocone, WithInitial.coconeEquiv_functor_obj_ι_app_star]
  rfl

private lemma root_leg2 : rootCocone.ι.app (WithInitial.of ⟨WalkingPair.left⟩) = scale 3 := by
  simp only [rootCocone, WithInitial.coconeEquiv_functor_obj_ι_app_of]
  rfl

private lemma root_leg3 : rootCocone.ι.app (WithInitial.of ⟨WalkingPair.right⟩) = scale 2 := by
  simp only [rootCocone, WithInitial.coconeEquiv_functor_obj_ι_app_of]
  rfl

private def intToSix : Z ⟶ N6 := ModuleCat.ofHom
  (Int.castAddHom (ZMod 6)).toIntLinearMap

private def modSix : I ⟶ sixComplex where
  f i := if h : i = 0 then by subst i; exact intToSix else 0
  comm' i j _ := by
    simp only [I, sixComplex, CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.zero_comp]

private lemma scale_six_mod : scale 6 ≫ modSix = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i = 0
  · subst i
    change ((scale 6).f 0 : Z ⟶ Z) ≫ intToSix = (0 : Z ⟶ N6)
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change intToSix.hom (((scale 6).f 0).hom x) = 0
    rw [scale_zero_apply]
    change ((6 * x : ℤ) : ZMod 6) = 0
    simp only [Int.cast_mul, show ((6 : ℤ) : ZMod 6) = 0 from by decide, zero_mul]
  · exact (I_isZero_X i hi).eq_of_src _ _

private def detectorArrow : reducedCocone.pt ⟶ sixComplex :=
  cokernel.desc alpha modSix (by rw [alpha_eq_scale]; exact scale_six_mod)

private abbrev detector : reducedCocone.pt.X 0 ⟶ N6 := detectorArrow.f 0
private abbrev quotient2 := ((cokernel.π (scale 2)).f 0).hom (1 : ℤ)
private abbrev quotient3 := ((cokernel.π (scale 3)).f 0).hom (1 : ℤ)
private abbrev quotientLeg2 := (reducedCocone.ι.app ⟨WalkingPair.left⟩).f 0
private abbrev quotientLeg3 := (reducedCocone.ι.app ⟨WalkingPair.right⟩).f 0

private lemma leg2_projection :
    cokernel.π (scale 2) ≫ reducedCocone.ι.app ⟨WalkingPair.left⟩ ≫ detectorArrow =
      scale 3 ≫ modSix := by
  let leg : cokernel (scale 2) ⟶ cokernel alpha :=
    reducedCocone.ι.app ⟨WalkingPair.left⟩
  let rootLeg : I ⟶ I := rootCocone.ι.app (WithInitial.of ⟨WalkingPair.left⟩)
  let reader : cokernel alpha ⟶ sixComplex := detectorArrow
  have hπ : cokernel.π (scale 2) ≫ leg = rootLeg ≫ cokernel.π alpha :=
    rootAdjoinedUnderCokernelCocone_π I rootColimit ⟨WalkingPair.left⟩
  have hreader : cokernel.π alpha ≫ reader = modSix :=
    cokernel.π_desc alpha modSix (by rw [alpha_eq_scale]; exact scale_six_mod)
  have hroot : rootLeg = scale 3 := root_leg2
  change cokernel.π (scale 2) ≫ leg ≫ reader = scale 3 ≫ modSix
  calc
    _ = (cokernel.π (scale 2) ≫ leg) ≫ reader := (Category.assoc _ _ _).symm
    _ = (rootLeg ≫ cokernel.π alpha) ≫ reader :=
      congrArg (fun f : I ⟶ cokernel alpha => f ≫ reader) hπ
    _ = rootLeg ≫ (cokernel.π alpha ≫ reader) := Category.assoc _ _ _
    _ = rootLeg ≫ modSix := congrArg (fun f : I ⟶ sixComplex => rootLeg ≫ f) hreader
    _ = scale 3 ≫ modSix := congrArg (fun f : I ⟶ I => f ≫ modSix) hroot

private lemma leg3_projection :
    cokernel.π (scale 3) ≫ reducedCocone.ι.app ⟨WalkingPair.right⟩ ≫ detectorArrow =
      scale 2 ≫ modSix := by
  let leg : cokernel (scale 3) ⟶ cokernel alpha :=
    reducedCocone.ι.app ⟨WalkingPair.right⟩
  let rootLeg : I ⟶ I := rootCocone.ι.app (WithInitial.of ⟨WalkingPair.right⟩)
  let reader : cokernel alpha ⟶ sixComplex := detectorArrow
  have hπ : cokernel.π (scale 3) ≫ leg = rootLeg ≫ cokernel.π alpha :=
    rootAdjoinedUnderCokernelCocone_π I rootColimit ⟨WalkingPair.right⟩
  have hreader : cokernel.π alpha ≫ reader = modSix :=
    cokernel.π_desc alpha modSix (by rw [alpha_eq_scale]; exact scale_six_mod)
  have hroot : rootLeg = scale 2 := root_leg3
  change cokernel.π (scale 3) ≫ leg ≫ reader = scale 2 ≫ modSix
  calc
    _ = (cokernel.π (scale 3) ≫ leg) ≫ reader := (Category.assoc _ _ _).symm
    _ = (rootLeg ≫ cokernel.π alpha) ≫ reader :=
      congrArg (fun f : I ⟶ cokernel alpha => f ≫ reader) hπ
    _ = rootLeg ≫ (cokernel.π alpha ≫ reader) := Category.assoc _ _ _
    _ = rootLeg ≫ modSix := congrArg (fun f : I ⟶ sixComplex => rootLeg ≫ f) hreader
    _ = scale 2 ≫ modSix := congrArg (fun f : I ⟶ I => f ≫ modSix) hroot

private lemma quotient2_value : detector.hom (quotientLeg2.hom quotient2) = (3 : ZMod 6) := by
  have h := congrArg (fun f : I ⟶ sixComplex => (f.f 0).hom (1 : ℤ)) leg2_projection
  change detector.hom (quotientLeg2.hom quotient2) =
    intToSix.hom (((scale 3).f 0).hom (1 : ℤ)) at h
  rw [scale_zero_apply] at h
  change detector.hom (quotientLeg2.hom quotient2) = (3 : ZMod 6) at h
  exact h

private lemma quotient3_value : detector.hom (quotientLeg3.hom quotient3) = (2 : ZMod 6) := by
  have h := congrArg (fun f : I ⟶ sixComplex => (f.f 0).hom (1 : ℤ)) leg3_projection
  change detector.hom (quotientLeg3.hom quotient3) =
    intToSix.hom (((scale 2).f 0).hom (1 : ℤ)) at h
  rw [scale_zero_apply] at h
  change detector.hom (quotientLeg3.hom quotient3) = (2 : ZMod 6) at h
  exact h

example : Nonempty (IsColimit reducedCocone) ∧
    detector.hom (quotientLeg2.hom quotient2) = (3 : ZMod 6) ∧
      quotient2 ≠ 0 ∧ quotientLeg2.hom quotient2 ≠ 0 := by
  refine ⟨⟨reducedColimit⟩, quotient2_value, ?_, ?_⟩
  · intro hz
    have hzero : detector.hom (quotientLeg2.hom quotient2) = 0 := by
      rw [hz]
      exact (congrArg detector.hom (map_zero quotientLeg2.hom)).trans
        (map_zero detector.hom)
    exact (by decide : (3 : ZMod 6) ≠ 0) (quotient2_value.symm.trans hzero)
  · intro hz
    have hzero : detector.hom (quotientLeg2.hom quotient2) = 0 :=
      (congrArg detector.hom hz).trans (map_zero detector.hom)
    exact (by decide : (3 : ZMod 6) ≠ 0) (quotient2_value.symm.trans hzero)

example : detector.hom (quotientLeg3.hom quotient3) = (2 : ZMod 6) ∧
    quotient3 ≠ 0 ∧ quotientLeg3.hom quotient3 ≠ 0 := by
  refine ⟨quotient3_value, ?_, ?_⟩
  · intro hz
    have hzero : detector.hom (quotientLeg3.hom quotient3) = 0 := by
      rw [hz]
      exact (congrArg detector.hom (map_zero quotientLeg3.hom)).trans
        (map_zero detector.hom)
    exact (by decide : (2 : ZMod 6) ≠ 0) (quotient3_value.symm.trans hzero)
  · intro hz
    have hzero : detector.hom (quotientLeg3.hom quotient3) = 0 :=
      (congrArg detector.hom hz).trans (map_zero detector.hom)
    exact (by decide : (2 : ZMod 6) ≠ 0) (quotient3_value.symm.trans hzero)

end AugmentedRegradingColimitValueClients.FixedSourceTwoThree

end


noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace AugmentedRegradingColimitValueClients.SourceKernelCokernel

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q : C := ModuleCat.of ℚ ℚ
private abbrev P : C := Q ⊞ Q
private abbrev i : C ⥤ C := 𝟭 C
private abbrev projection : P ⟶ Q := biprod.fst
private abbrev inclusion : Q ⟶ P := biprod.inr

/-- The identity functor reflects the canonical abelian exact structure on every sequence. -/
private instance identityReflection : i.ReflectsAdmissibleExact where
  reflects_admissibleExact S hS := by
    change (S.map (𝟭 C)).ShortExact at hS
    change S.ShortExact
    simpa only [ShortComplex.map_id] using hS

private def kernelClosure : ∀ {U V : C} (f : U ⟶ V) [Epi f],
    i.essImage U → i.essImage V → i.essImage (kernel f) := by
  intro U V f _ _ _
  exact ⟨kernel f, ⟨Iso.refl _⟩⟩

private abbrev rawSequence : ShortComplex C :=
  ShortComplex.mk inclusion projection (by simp)

private def rawSplitting : rawSequence.Splitting where
  r := biprod.snd
  s := biprod.inl
  f_r := by exact biprod.inr_snd
  s_g := by exact biprod.inl_fst
  id := by
    change (biprod.snd : P ⟶ Q) ≫ inclusion +
      projection ≫ (biprod.inl : Q ⟶ P) = 𝟙 P
    rw [add_comm, biprod.total]

/-- This ambient kernel proof uses only the independently chosen biproduct splitting. -/
private def ambientKernel : IsLimit (KernelFork.ofι (f := projection) inclusion (by simp)) :=
  rawSplitting.shortExact.fIsKernel

private abbrev chosenLift : Functor.KernelLift i projection :=
  i.kernelLiftOfEpi kernelClosure projection

private def sourceKernel : IsLimit
    (KernelFork.ofι (f := projection) chosenLift.ι chosenLift.zero) :=
  chosenLift.isLimit

private def sourceCokernel : IsColimit
    (CokernelCofork.ofπ (f := chosenLift.ι) projection chosenLift.zero) :=
  chosenLift.isColimit

/-- The raw second injection is formed before applying the source lifting API. -/
private def rawInputFork : KernelFork projection :=
  KernelFork.ofι inclusion (by simp : inclusion ≫ projection = 0)

private def liftedSecond : Q ⟶ chosenLift.K := sourceKernel.lift rawInputFork

/-- The reader uses the independent ambient kernel, rather than the tested source limit. -/
private def ambientReader : chosenLift.K ⟶ Q :=
  ambientKernel.lift (KernelFork.ofι (f := projection) chosenLift.ι chosenLift.zero)

private lemma liftedSecond_reader : liftedSecond ≫ ambientReader = 𝟙 Q := by
  have hs := sourceKernel.fac rawInputFork WalkingParallelPair.zero
  change liftedSecond ≫ chosenLift.ι = inclusion at hs
  have hr := ambientKernel.fac (KernelFork.ofι (f := projection) chosenLift.ι chosenLift.zero)
    WalkingParallelPair.zero
  change ambientReader ≫ inclusion = chosenLift.ι at hr
  apply (cancel_mono inclusion).1
  calc
    (liftedSecond ≫ ambientReader) ≫ inclusion =
        liftedSecond ≫ (ambientReader ≫ inclusion) := Category.assoc _ _ _
    _ = liftedSecond ≫ chosenLift.ι := congrArg (fun f => liftedSecond ≫ f) hr
    _ = inclusion := hs
    _ = (𝟙 Q) ≫ inclusion := (Category.id_comp inclusion).symm

/-- Reflection yields a source kernel, and the second injection lifts with nonzero coordinate. -/
example : ExactCategory.IsAdmissibleExact chosenLift.shortComplex ∧
    (liftedSecond ≫ ambientReader).hom (1 : ℚ) = 1 ∧ liftedSecond ≠ 0 := by
  have hv : (liftedSecond ≫ ambientReader).hom (1 : ℚ) = 1 := by
    rw [liftedSecond_reader]
    rfl
  refine ⟨chosenLift.isAdmissibleExact, hv, ?_⟩
  intro hz
  have hzero : (liftedSecond ≫ ambientReader).hom (1 : ℚ) = 0 := by
    rw [hz, zero_comp]
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
  exact one_ne_zero (hv.symm.trans hzero)

private abbrev doubleFirst : P ⟶ Q := (2 : ℤ) • projection

private lemma inclusion_doubleFirst : chosenLift.ι ≫ doubleFirst = 0 := by
  simp only [doubleFirst, Preadditive.comp_zsmul, chosenLift.zero, smul_zero]

/-- The input cofork is the raw twice-first-coordinate map, with its vanishing relation. -/
private def rawOutputCofork : CokernelCofork chosenLift.ι :=
  CokernelCofork.ofπ doubleFirst inclusion_doubleFirst

private def descendedDouble : Q ⟶ Q := sourceCokernel.desc rawOutputCofork

private lemma descendedDouble_two : descendedDouble = (2 : ℤ) • 𝟙 Q := by
  have h := sourceCokernel.fac rawOutputCofork WalkingParallelPair.one
  change projection ≫ descendedDouble = doubleFirst at h
  have htwo : projection ≫ ((2 : ℤ) • 𝟙 Q) = doubleFirst := by
    simp only [doubleFirst, Preadditive.comp_zsmul, Category.comp_id]
  exact (cancel_epi projection).1 (h.trans htwo.symm)

/-- The source cokernel descends twice the first projection to multiplication by two. -/
example : descendedDouble.hom (1 : ℚ) = 2 ∧ descendedDouble ≠ 0 := by
  have hv : descendedDouble.hom (1 : ℚ) = (2 : ℚ) := by
    rw [descendedDouble_two]
    simp only [ModuleCat.hom_zsmul, LinearMap.smul_apply, ModuleCat.hom_id,
      LinearMap.id_apply]
    norm_num
  refine ⟨hv, ?_⟩
  intro hz
  have hzero : descendedDouble.hom (1 : ℚ) = 0 := by
    rw [hz]
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
  have h : (2 : ℚ) = 0 := hv.symm.trans hzero
  norm_num at h

end AugmentedRegradingColimitValueClients.SourceKernelCokernel

end
