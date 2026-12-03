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

import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplex
import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplexMappingCone
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Data.ZMod.Basic

/-!
# A genuine torsion two-term filtered complex

The coefficient ring is ℤ/6. The complex has a degree−1 generator ε, a degree0 unit,
and differential dε=2. Its first nonzero filtration piece is the degree0 subcomplex;
its final piece is the whole complex. The inclusions are proved monic, so the general
quotient-complex factory supplies actual interval cohomology and exact sequences.
Raw cone and quotient cycle classes are constructed independently in this same complex.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Preadditive
open scoped Classical ZeroObject

namespace FilteredKoszulModel

private abbrev R := ZMod 6
private abbrev C := ModuleCat.{0} R
private abbrev A : C := ModuleCat.of R R
private abbrev c := ComplexShape.up ℤ

private abbrev K : CochainComplex C ℤ where
  X i := if i = -1 ∨ i = 0 then A else 0
  d i j := if h : i = -1 ∧ j = 0 then
    eqToHom (by simp [h.1]) ≫ (2 • 𝟙 A) ≫ eqToHom (by simp [h.2]) else 0
  shape i j hij := by
    by_cases h : i = -1 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := h
      exact False.elim (hij (by change (-1 : ℤ) + 1 = 0; omega))
    · simp only [dite_eq_right h]
  d_comp_d' i j k hij hjk := by
    by_cases h : i = -1 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := h
      have h' : ¬ ((0 : ℤ) = -1 ∧ k = 0) := by omega
      simp only [dite_eq_right h', CategoryTheory.Limits.comp_zero]
    · simp only [dite_eq_right h, CategoryTheory.Limits.zero_comp]

private abbrev F₀ : CochainComplex C ℤ := (HomologicalComplex.single C c 0).obj A
private abbrev O : CochainComplex C ℤ := HomologicalComplex.zero

private def inclusion : F₀ ⟶ K := HomologicalComplex.mkHomFromSingle
  (eqToHom (by simp)) (by
    intro j hj
    have h0 : K.d 0 j = 0 := by simp [K]
    rw [h0]
    exact CategoryTheory.Limits.comp_zero)

private theorem inclusion_f_zero : inclusion.f 0 =
    (HomologicalComplex.singleObjXSelf c 0 A).hom ≫ (eqToHom (by simp) : A ⟶ K.X 0) := by
  dsimp only [inclusion]
  exact HomologicalComplex.mkHomFromSingle_f _ _

private instance inclusion_mono : Mono inclusion := by
  apply HomologicalComplex.mono_of_mono_f
  intro i
  by_cases hi : i = 0
  · subst i
    rw [inclusion_f_zero]
    infer_instance
  · have hz : IsZero (F₀.X i) := HomologicalComplex.isZero_single_obj_X c 0 A i hi
    exact ⟨fun f g _ => hz.eq_of_tgt _ _⟩

private instance zero_mono : Mono (0 : O ⟶ F₀) :=
  ⟨fun f g _ => HomologicalComplex.isZero_zero.eq_of_tgt _ _⟩

private abbrev diagram : Fin 3 ⥤ CochainComplex C ℤ := mk₂ (0 : O ⟶ F₀) inclusion

private theorem diagram_mono {i j : Fin 3} (f : i ⟶ j) : Mono (diagram.map f) := by
  have h01 : Mono (diagram.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide))) := by
    change Mono (0 : O ⟶ F₀)
    infer_instance
  have h02 : Mono (diagram.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide))) := by
    change Mono ((0 : O ⟶ F₀) ≫ inclusion)
    infer_instance
  have h12 : Mono (diagram.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide))) := by
    change Mono inclusion
    infer_instance
  have hle : i.val ≤ j.val := leOfHom f
  have hf : f = homOfLE (leOfHom f) := Subsingleton.elim _ _
  rw [hf]
  fin_cases i <;> fin_cases j
  all_goals dsimp only at hle
  all_goals first
    | exact False.elim (by omega)
    | exact h01
    | exact h02
    | exact h12
    | exact (show Mono (diagram.map (𝟙 _)) from by
        rw [CategoryTheory.Functor.map_id]
        infer_instance)

private abbrev Y : CategoryTheory.Abelian.SpectralObject C (Fin 3) :=
  CategoryTheory.Abelian.SpectralObject.ofMonicComplexDiagram diagram (fun f => diagram_mono f)

private abbrev ε : ↥(K.X (-1)) := (1 : R)
private abbrev unit : ↥(K.X 0) := (1 : R)

example : (K.d (-1) 0).hom ε = (2 : R) := by
  change (2 : R) * 1 = 2
  rfl

example : (K.d (-1) 0).hom ε ≠ 0 := by
  change (2 : R) * 1 ≠ 0
  decide

example : Mono inclusion := inferInstance

example : (CategoryTheory.Abelian.SpectralObject.intervalQuotientSequence diagram
    (mk₂ (homOfLE (show (0 : Fin 3) ≤ 1 by decide))
      (homOfLE (show (1 : Fin 3) ≤ 2 by decide)))).ShortExact :=
  CategoryTheory.Abelian.SpectralObject.intervalQuotientSequence_shortExact diagram
    (fun f => diagram_mono f) _

example : (Y.H (-1)).obj (mk₁ (homOfLE (show (1 : Fin 3) ≤ 2 by decide))) =
    (cokernel (diagram.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide)))).homology (-1) := rfl

private abbrev Q := cokernel inclusion
private abbrev π : K ⟶ Q := cokernel.π inclusion
private abbrev S : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk inclusion π (cokernel.condition inclusion)

private theorem shortExact : S.ShortExact where
  mono_f := inclusion_mono
  epi_g := inferInstance
  exact := CategoryTheory.ShortComplex.exact_cokernel inclusion

private abbrev εMap : A ⟶ K.X (-1) := eqToHom (by simp)
private abbrev quotientRepresentative : A ⟶ Q.X (-1) := εMap ≫ π.f (-1)
private abbrev lowerRepresentative : A ⟶ F₀.X 0 :=
  (2 • 𝟙 A) ≫ (HomologicalComplex.singleObjXSelf c 0 A).inv

private theorem quotient_cycle : quotientRepresentative ≫ Q.d (-1) 0 = 0 := by
  have hc := π.comm (-1) 0
  have hi : lowerRepresentative ≫ inclusion.f 0 = εMap ≫ K.d (-1) 0 := by
    rw [inclusion_f_zero]
    simp [lowerRepresentative, εMap, K]
  have hz := HomologicalComplex.congr_hom (cokernel.condition inclusion) 0
  change inclusion.f 0 ≫ π.f 0 = 0 at hz
  calc
    quotientRepresentative ≫ Q.d (-1) 0 = εMap ≫ K.d (-1) 0 ≫ π.f 0 := by
      simpa only [quotientRepresentative, Category.assoc] using
        congrArg (fun f => εMap ≫ f) hc
    _ = lowerRepresentative ≫ inclusion.f 0 ≫ π.f 0 := by
      simpa only [Category.assoc] using congrArg (fun f => f ≫ π.f 0) hi.symm
    _ = 0 := by rw [hz]; exact CategoryTheory.Limits.comp_zero

private theorem boundary_lift :
    lowerRepresentative ≫ inclusion.f 0 = εMap ≫ K.d (-1) 0 := by
  rw [inclusion_f_zero]
  simp [lowerRepresentative, εMap, K]

private theorem next_neg_one : c.next (-1) = 0 := c.next_eq' rfl
private theorem next_zero : c.next 0 = 1 := c.next_eq' rfl

-- The cone cycle is fixed from the model before any comparison map is tested.
private abbrev rawCone : CochainComplex C ℤ := CochainComplex.mappingCone inclusion

private abbrev rawConeRepresentative : A ⟶ rawCone.X (-1) :=
  (-lowerRepresentative) ≫ (CochainComplex.mappingCone.inl inclusion).v 0 (-1) (by rfl) +
    εMap ≫ (CochainComplex.mappingCone.inr inclusion).f (-1)

private theorem rawCone_first :
    rawConeRepresentative ≫ (CochainComplex.mappingCone.fst inclusion).1.v (-1) 0
      (by rfl) = -lowerRepresentative := by
  simp only [rawConeRepresentative, add_comp, neg_comp, Category.assoc,
    CochainComplex.mappingCone.inl_v_fst_v, CochainComplex.mappingCone.inr_f_fst_v,
    Category.comp_id, comp_zero, add_zero]

private theorem rawCone_second :
    rawConeRepresentative ≫ (CochainComplex.mappingCone.snd inclusion).v (-1) (-1)
      (add_zero _) = εMap := by
  simp only [rawConeRepresentative, add_comp, neg_comp, Category.assoc,
    CochainComplex.mappingCone.inl_v_snd_v, CochainComplex.mappingCone.inr_f_snd_v,
    comp_zero, neg_zero, zero_add, Category.comp_id]

private theorem rawCone_cycle : rawConeRepresentative ≫ rawCone.d (-1) 0 = 0 := by
  apply CochainComplex.mappingCone.ext_to inclusion 0 1 (by rfl)
  · have hd : rawCone.d (-1) 0 ≫
        (CochainComplex.mappingCone.fst inclusion).1.v 0 1 (by rfl) = 0 := by
      rw [CochainComplex.mappingCone.d_fst_v inclusion (-1) 0 1 (by rfl) (by rfl),
        HomologicalComplex.single_obj_d]
      have hz := CategoryTheory.Limits.comp_zero
        (f := (CochainComplex.mappingCone.fst inclusion).1.v (-1) 0 (by rfl))
        (Z := F₀.X 1)
      exact (congrArg (fun a : rawCone.X (-1) ⟶ F₀.X 1 => -a) hz).trans neg_zero
    simpa only [Category.assoc, hd, comp_zero, zero_comp]
  · have hs : rawConeRepresentative ≫ rawCone.d (-1) 0 ≫
        (CochainComplex.mappingCone.snd inclusion).v 0 0 (add_zero _) = 0 := by
      calc
        _ = (rawConeRepresentative ≫
              (CochainComplex.mappingCone.fst inclusion).1.v (-1) 0 (by rfl)) ≫
                inclusion.f 0 +
            (rawConeRepresentative ≫
              (CochainComplex.mappingCone.snd inclusion).v (-1) (-1) (add_zero _)) ≫
                K.d (-1) 0 := by
          rw [Category.assoc, CochainComplex.mappingCone.d_snd_v inclusion (-1) 0
            (by rfl), comp_add]
          simp only [Category.assoc]
        _ = (-lowerRepresentative) ≫ inclusion.f 0 + εMap ≫ K.d (-1) 0 := by
          rw [rawCone_first, rawCone_second]
        _ = 0 := by
          rw [neg_comp, boundary_lift]
          exact neg_add_cancel _
    simpa only [Category.assoc, zero_comp] using hs

private abbrev rawConeCycles : A ⟶ rawCone.cycles (-1) :=
  rawCone.liftCycles rawConeRepresentative 0 next_neg_one rawCone_cycle

private abbrev rawConeClass : A ⟶ rawCone.homology (-1) :=
  rawConeCycles ≫ rawCone.homologyπ (-1)

private theorem rawCone_quotient_representative :
    rawConeRepresentative ≫
      (CochainComplex.mappingCone.descShortComplex S).f (-1) = quotientRepresentative := by
  have h₀ : (CochainComplex.mappingCone.inl inclusion).v 0 (-1) (by rfl) ≫
      (CochainComplex.mappingCone.descShortComplex S).f (-1) = 0 :=
    CochainComplex.mappingCone.inl_v_descShortComplex_f S 0 (-1) (by rfl)
  have h₁ : (CochainComplex.mappingCone.inr inclusion).f (-1) ≫
      (CochainComplex.mappingCone.descShortComplex S).f (-1) = π.f (-1) :=
    CochainComplex.mappingCone.inr_f_descShortComplex_f S (-1)
  simp only [rawConeRepresentative, add_comp, neg_comp, Category.assoc, h₀, h₁,
    comp_zero, neg_zero, zero_add]

private theorem rawCone_to_quotient_class :
    rawConeClass ≫ HomologicalComplex.homologyMap
      (CochainComplex.mappingCone.descShortComplex S) (-1) =
    Q.liftCycles quotientRepresentative 0 next_neg_one quotient_cycle ≫
      Q.homologyπ (-1) := by
  dsimp only [rawConeClass, rawConeCycles]
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
  simpa only [rawCone_quotient_representative]

-- This is the actual native triangle component, decoded through the shift, not a
-- user-supplied boundary output. Its cochain is Mathlib's negative first projection.
private abbrev nativeMinusFirst : rawCone.X (-1) ⟶ F₀.X 0 :=
  (CochainComplex.mappingCone.triangle inclusion).mor₃.f (-1) ≫
    (F₀.shiftFunctorObjXIso 1 (-1) 0 (by rfl)).hom

private theorem native_minus_first_of_raw :
    rawConeRepresentative ≫ nativeMinusFirst = lowerRepresentative := by
  simp only [nativeMinusFirst, rawConeRepresentative, add_comp, neg_comp,
    Category.assoc, CochainComplex.mappingCone.inl_v_triangle_mor₃_f_assoc,
    CochainComplex.mappingCone.inr_f_triangle_mor₃_f_assoc,
    comp_neg, neg_neg, comp_zero, zero_comp, neg_zero, add_zero,
    Iso.inv_hom_id, Category.comp_id]

private abbrev nativeConeBoundary : rawCone.homology (-1) ⟶ F₀.homology 0 :=
  (HomologicalComplex.homologyFunctor C c 0).shiftMap
    (CochainComplex.mappingCone.triangle inclusion).mor₃ (-1) 0 (by decide)

private theorem native_boundary_on_raw :
    rawConeClass ≫ nativeConeBoundary =
    F₀.liftCycles lowerRepresentative 1 next_zero (by
      rw [HomologicalComplex.single_obj_d]
      exact CategoryTheory.Limits.comp_zero) ≫ F₀.homologyπ 0 := by
  let e : (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)) ⋙
      HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) (-1) ≅
        HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0 :=
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso
      1 (-1) 0 (by decide)
  have hb : nativeConeBoundary = HomologicalComplex.homologyMap
      (CochainComplex.mappingCone.triangle inclusion).mor₃ (-1) ≫
        e.hom.app ((CochainComplex.mappingCone.triangle inclusion).obj₁) := rfl
  dsimp only [rawConeClass, rawConeCycles]
  rw [hb, Category.assoc, HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
  rw [((CochainComplex.mappingCone.triangle inclusion).obj₁).liftCycles_shift_homologyπ_assoc
    _ _ _ _ 0 (by decide) 1 next_zero]
  dsimp only [e]
  erw [Iso.inv_hom_id_app]
  have hr : rawConeRepresentative ≫
      (CochainComplex.mappingCone.triangle inclusion).mor₃.f (-1) ≫
        (((CochainComplex.mappingCone.triangle inclusion).obj₁).shiftFunctorObjXIso
          1 (-1) 0 (by rfl)).hom = lowerRepresentative :=
    native_minus_first_of_raw
  let decoded : A ⟶ F₀.X 0 :=
    (rawConeRepresentative ≫ (CochainComplex.mappingCone.triangle inclusion).mor₃.f (-1)) ≫
      (((CochainComplex.mappingCone.triangle inclusion).obj₁).shiftFunctorObjXIso
        1 (-1) 0 (by rfl)).hom
  let cycleClass : (A ⟶ F₀.X 0) → (A ⟶ F₀.homology 0) := fun g =>
    F₀.liftCycles g 1 next_zero (by
      rw [HomologicalComplex.single_obj_d]
      exact CategoryTheory.Limits.comp_zero) ≫ F₀.homologyπ 0
  have hd : decoded = lowerRepresentative :=
    (Category.assoc rawConeRepresentative
      ((CochainComplex.mappingCone.triangle inclusion).mor₃.f (-1))
      (((CochainComplex.mappingCone.triangle inclusion).obj₁).shiftFunctorObjXIso
        1 (-1) 0 (by rfl)).hom).trans hr
  calc
    _ = cycleClass decoded := by
      exact congrArg (fun g : F₀.cycles 0 ⟶ F₀.homology 0 =>
        F₀.liftCycles decoded 1 next_zero (by
          rw [HomologicalComplex.single_obj_d]
          exact CategoryTheory.Limits.comp_zero) ≫ g)
        (Category.comp_id (F₀.homologyπ 0))
    _ = cycleClass lowerRepresentative := congrArg cycleClass hd

-- Only the existing native triangle comparison is used here. The connecting-map
-- diagram chase remains in Mathlib; this client supplies no delta equation engine.
private theorem native_boundary_desc :
    nativeConeBoundary = HomologicalComplex.homologyMap
      (CochainComplex.mappingCone.descShortComplex S) (-1) ≫
        shortExact.δ (-1) 0 (by rfl) := by
  let e₀ := (HomotopyCategory.homologyFunctorFactors C c (-1)).app rawCone
  let e₁ := (HomotopyCategory.homologyFunctorFactors C c 0).app F₀
  apply (cancel_epi e₀.hom).mp
  apply (cancel_mono e₁.inv).mp
  have hn := CochainComplex.homologySequenceδ_quotient_mapTriangle_obj
    (CochainComplex.mappingCone.triangle inclusion) (-1) 0 (by rfl)
  have hs := CochainComplex.mappingCone.homologySequenceδ_triangleh
    shortExact (-1) 0 (by rfl)
  dsimp only [e₀, e₁]
  change ((HomotopyCategory.homologyFunctorFactors C c (-1)).hom.app rawCone ≫
      nativeConeBoundary) ≫ (HomotopyCategory.homologyFunctorFactors C c 0).inv.app F₀ =
    (HomotopyCategory.homologyFunctorFactors C c (-1)).hom.app rawCone ≫
      HomologicalComplex.homologyMap (CochainComplex.mappingCone.descShortComplex S) (-1) ≫
        shortExact.δ (-1) 0 (by rfl) ≫
          (HomotopyCategory.homologyFunctorFactors C c 0).inv.app F₀
  let E : (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)) ⋙
      HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) (-1) ≅
        HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0 :=
    CochainComplex.ShiftSequence.shiftIso C 1 (-1) 0 (by decide)
  let b : rawCone.homology (-1) ⟶ F₀.homology 0 :=
    HomologicalComplex.homologyMap (CochainComplex.mappingCone.triangle inclusion).mor₃
      (-1) ≫ E.hom.app F₀
  have hb : nativeConeBoundary = b := rfl
  have hn' :
      (HomotopyCategory.homologyFunctor C c 0).homologySequenceδ
          ((HomotopyCategory.quotient C c).mapTriangle.obj
            (CochainComplex.mappingCone.triangle inclusion)) (-1) 0 (by rfl) =
        e₀.hom ≫ b ≫ e₁.inv := by
    exact hn
  have hs' :
      (HomotopyCategory.homologyFunctor C c 0).homologySequenceδ
          (CochainComplex.mappingCone.triangleh inclusion) (-1) 0 (by rfl) =
        e₀.hom ≫ HomologicalComplex.homologyMap
          (CochainComplex.mappingCone.descShortComplex S) (-1) ≫
            shortExact.δ (-1) 0 (by rfl) ≫ e₁.inv := by
    exact hs
  have htyped : e₀.hom ≫ b ≫ e₁.inv = e₀.hom ≫
      HomologicalComplex.homologyMap (CochainComplex.mappingCone.descShortComplex S) (-1) ≫
        shortExact.δ (-1) 0 (by rfl) ≫ e₁.inv := hn'.symm.trans hs'
  have hstart : (e₀.hom ≫ nativeConeBoundary) ≫ e₁.inv = e₀.hom ≫ b ≫ e₁.inv :=
    (congrArg (fun a : rawCone.homology (-1) ⟶ F₀.homology 0 =>
      (e₀.hom ≫ a) ≫ e₁.inv) hb).trans (Category.assoc _ _ _)
  exact hstart.trans htyped

private theorem represented_boundary :
    Q.liftCycles quotientRepresentative 0 next_neg_one quotient_cycle ≫ Q.homologyπ (-1) ≫
      shortExact.δ (-1) 0 (by rfl) =
    F₀.liftCycles lowerRepresentative 1 next_zero (by
      change lowerRepresentative ≫ F₀.d 0 1 = 0
      rw [HomologicalComplex.single_obj_d]
      exact CategoryTheory.Limits.comp_zero) ≫ F₀.homologyπ 0 := by
  calc
    _ = (rawConeClass ≫ HomologicalComplex.homologyMap
          (CochainComplex.mappingCone.descShortComplex S) (-1)) ≫
        shortExact.δ (-1) 0 (by rfl) := by
      rw [rawCone_to_quotient_class, Category.assoc]
    _ = rawConeClass ≫ nativeConeBoundary := by
      rw [native_boundary_desc]
      simp only [Category.assoc]
    _ = _ := native_boundary_on_raw

private abbrev lowerHomologyIso := HomologicalComplex.singleObjHomologySelfIso c 0 A

example : Q.liftCycles quotientRepresentative 0 next_neg_one quotient_cycle ≫
    Q.homologyπ (-1) ≫ shortExact.δ (-1) 0 (by rfl) =
    F₀.liftCycles lowerRepresentative 1 next_zero (by
      rw [HomologicalComplex.single_obj_d]
      exact CategoryTheory.Limits.comp_zero) ≫ F₀.homologyπ 0 := represented_boundary

private abbrev lowerCycle : A ⟶ F₀.cycles 0 :=
  F₀.liftCycles lowerRepresentative 1 next_zero (by
    rw [HomologicalComplex.single_obj_d]
    exact CategoryTheory.Limits.comp_zero)

private theorem lower_cycle_coordinate : lowerCycle ≫
    (HomologicalComplex.singleObjCyclesSelfIso c 0 A).hom = 2 • 𝟙 A := by
  have hl := HomologicalComplex.liftCycles_i F₀ lowerRepresentative 1 next_zero
    (by rw [HomologicalComplex.single_obj_d]; exact CategoryTheory.Limits.comp_zero)
  have hi := HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles c 0 A
  have hc : lowerCycle = (2 • 𝟙 A) ≫
      (HomologicalComplex.singleObjCyclesSelfIso c 0 A).inv := by
    apply (cancel_mono (F₀.iCycles 0)).1
    rw [Category.assoc, hi]
    exact hl
  rw [hc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem lower_homology_coordinate :
    lowerCycle ≫ F₀.homologyπ 0 ≫ lowerHomologyIso.hom = 2 • 𝟙 A := by
  rw [HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom]
  exact lower_cycle_coordinate

example : (lowerCycle ≫ F₀.homologyπ 0 ≫ lowerHomologyIso.hom).hom (1 : R) = (2 : R) := by
  rw [lower_homology_coordinate]
  rfl

example : (lowerCycle ≫ F₀.homologyπ 0).hom (1 : R) ≠ 0 := by
  intro h
  have hx := congrArg (fun f : A ⟶ A => f.hom (1 : R)) lower_homology_coordinate
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h hx
  rw [h, map_zero] at hx
  change (0 : R) = 2 at hx
  exact (by decide : (0 : R) ≠ 2) hx

example : (Q.liftCycles quotientRepresentative 0 next_neg_one quotient_cycle ≫
    Q.homologyπ (-1) ≫ shortExact.δ (-1) 0 (by rfl) ≫ lowerHomologyIso.hom).hom
      (1 : R) = (2 : R) := by
  have h := congrArg (fun f : A ⟶ F₀.homology 0 => f ≫ lowerHomologyIso.hom)
    represented_boundary
  change Q.liftCycles quotientRepresentative 0 next_neg_one quotient_cycle ≫
      Q.homologyπ (-1) ≫ shortExact.δ (-1) 0 (by rfl) ≫ lowerHomologyIso.hom =
    lowerCycle ≫ F₀.homologyπ 0 ≫ lowerHomologyIso.hom at h
  rw [h, lower_homology_coordinate]
  rfl

private abbrev f01 : (0 : Fin 3) ⟶ 1 := homOfLE (by decide)
private abbrev f12 : (1 : Fin 3) ⟶ 2 := homOfLE (by decide)
private abbrev triple := mk₂ f01 f12
private abbrev T := CategoryTheory.Abelian.SpectralObject.intervalQuotientSequence diagram triple

private theorem triple_shortExact : T.ShortExact :=
  CategoryTheory.Abelian.SpectralObject.intervalQuotientSequence_shortExact diagram
    (fun f => diagram_mono f) triple

private def quotientSequenceMap : S ⟶ T where
  τ₁ := cokernel.π (diagram.map f01)
  τ₂ := cokernel.π (diagram.map (f01 ≫ f12))
  τ₃ := 𝟙 Q
  comm₁₂ := by
    change cokernel.π (0 : O ⟶ F₀) ≫
      cokernel.map (0 : O ⟶ F₀) ((0 : O ⟶ F₀) ≫ inclusion) (𝟙 O) inclusion
        (by simp only [Category.id_comp]) =
        inclusion ≫ cokernel.π ((0 : O ⟶ F₀) ≫ inclusion)
    exact cokernel.π_desc _ _ _
  comm₂₃ := by
    change cokernel.π ((0 : O ⟶ F₀) ≫ inclusion) ≫
      cokernel.map ((0 : O ⟶ F₀) ≫ inclusion) inclusion (0 : O ⟶ F₀) (𝟙 K)
        (by simp only [Category.comp_id]) =
        π ≫ 𝟙 Q
    simp only [cokernel.map, cokernel.π_desc, Category.id_comp, Category.comp_id]

private theorem rel_neg_one_zero : c.Rel (-1) 0 := by
  change (-1 : ℤ) + 1 = 0
  omega

private theorem factory_boundary_transport :
    shortExact.δ (-1) 0 (by rfl) ≫
      HomologicalComplex.homologyMap quotientSequenceMap.τ₁ 0 =
    (Y.δ f01 f12 (-1) 0 (by rfl)) := by
  let dS : Q.homology (-1) ⟶ F₀.homology 0 := shortExact.δ (-1) 0 rel_neg_one_zero
  let dT : Q.homology (-1) ⟶ T.X₁.homology 0 := triple_shortExact.δ (-1) 0 rel_neg_one_zero
  have h : dS ≫ HomologicalComplex.homologyMap quotientSequenceMap.τ₁ 0 =
      HomologicalComplex.homologyMap (𝟙 Q) (-1) ≫ dT :=
    HomologicalComplex.HomologySequence.δ_naturality quotientSequenceMap
      shortExact triple_shortExact (-1) 0 rel_neg_one_zero
  have hid : HomologicalComplex.homologyMap (𝟙 Q) (-1) = 𝟙 (Q.homology (-1)) :=
    (HomologicalComplex.homologyFunctor C c (-1)).map_id Q
  have hright : HomologicalComplex.homologyMap (𝟙 Q) (-1) ≫ dT = dT :=
    (congrArg (fun f : Q.homology (-1) ⟶ Q.homology (-1) => f ≫ dT) hid).trans
      (Category.id_comp dT)
  change dS ≫ HomologicalComplex.homologyMap quotientSequenceMap.τ₁ 0 = dT
  exact h.trans hright

example : shortExact.δ (-1) 0 (by rfl) ≫
    HomologicalComplex.homologyMap quotientSequenceMap.τ₁ 0 =
      Y.δ f01 f12 (-1) 0 (by rfl) := factory_boundary_transport

private instance first_comparison_isIso : IsIso quotientSequenceMap.τ₁ := by
  change IsIso (cokernel.π (0 : O ⟶ F₀))
  infer_instance

private abbrev lowerFactoryIso := asIso
  (HomologicalComplex.homologyMap quotientSequenceMap.τ₁ 0)

private abbrev factoryCycleClass : A ⟶ Q.homology (-1) :=
  Q.liftCycles quotientRepresentative 0 next_neg_one quotient_cycle ≫ Q.homologyπ (-1)

private theorem factory_boundary_coordinate :
    factoryCycleClass ≫ Y.δ f01 f12 (-1) 0 (by rfl) ≫
      lowerFactoryIso.inv ≫ lowerHomologyIso.hom = 2 • 𝟙 A := by
  rw [← factory_boundary_transport]
  change factoryCycleClass ≫ shortExact.δ (-1) 0 (by rfl) ≫
    lowerFactoryIso.hom ≫ lowerFactoryIso.inv ≫ lowerHomologyIso.hom = _
  rw [Iso.hom_inv_id_assoc]
  have h := congrArg (fun f : A ⟶ F₀.homology 0 => f ≫ lowerHomologyIso.hom)
    represented_boundary
  change factoryCycleClass ≫ shortExact.δ (-1) 0 (by rfl) ≫ lowerHomologyIso.hom =
    lowerCycle ≫ F₀.homologyπ 0 ≫ lowerHomologyIso.hom at h
  exact h.trans lower_homology_coordinate

example : (factoryCycleClass ≫ Y.δ f01 f12 (-1) 0 (by rfl) ≫
    lowerFactoryIso.inv ≫ lowerHomologyIso.hom).hom (1 : R) = (2 : R) := by
  rw [factory_boundary_coordinate]
  rfl

example : (factoryCycleClass ≫ Y.δ f01 f12 (-1) 0 (by rfl)).hom (1 : R) ≠ 0 := by
  intro h
  let z : A ⟶ (Y.H 0).obj (mk₁ f01) := factoryCycleClass ≫ Y.δ f01 f12 (-1) 0 (by rfl)
  let post : (Y.H 0).obj (mk₁ f01) ⟶ A := lowerFactoryIso.inv ≫ lowerHomologyIso.hom
  have hc := congrArg (fun f : A ⟶ A => f.hom (1 : R)) factory_boundary_coordinate
  change post.hom (z.hom (1 : R)) = (2 : R) at hc
  change z.hom (1 : R) = 0 at h
  rw [h, map_zero] at hc
  exact (by decide : (0 : R) ≠ 2) hc

-- Independent controls distinguish the actual negative first projection from +fst.
private theorem raw_first_coordinate :
    rawConeRepresentative ≫ (CochainComplex.mappingCone.fst inclusion).1.v (-1) 0
      (by rfl) ≫ (HomologicalComplex.singleObjXSelf c 0 A).hom = -(2 • 𝟙 A) := by
  rw [← Category.assoc, rawCone_first]
  simp only [lowerRepresentative, neg_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private theorem native_first_coordinate :
    rawConeRepresentative ≫ nativeMinusFirst ≫
      (HomologicalComplex.singleObjXSelf c 0 A).hom = 2 • 𝟙 A := by
  rw [← Category.assoc, native_minus_first_of_raw]
  simp only [lowerRepresentative, Category.assoc, Iso.inv_hom_id, Category.comp_id]

example : (rawConeRepresentative ≫ (CochainComplex.mappingCone.fst inclusion).1.v
    (-1) 0 (by rfl) ≫ (HomologicalComplex.singleObjXSelf c 0 A).hom).hom
      (1 : R) = (-2 : R) := by
  rw [raw_first_coordinate]
  rfl

example : (rawConeRepresentative ≫ (CochainComplex.mappingCone.snd inclusion).v
    (-1) (-1) (add_zero _)).hom (1 : R) = (1 : R) := by
  rw [rawCone_second]
  rfl

example : (rawConeRepresentative ≫ nativeMinusFirst ≫
    (HomologicalComplex.singleObjXSelf c 0 A).hom).hom (1 : R) = (2 : R) := by
  rw [native_first_coordinate]
  rfl

example : (rawConeRepresentative ≫ nativeMinusFirst ≫
    (HomologicalComplex.singleObjXSelf c 0 A).hom).hom (1 : R) ≠ (-2 : R) := by
  rw [native_first_coordinate]
  change (2 : R) ≠ (-2 : R)
  decide

private abbrev nativeSpectralObject :
    CategoryTheory.Abelian.SpectralObject C (Fin 3) :=
  ((HomotopyCategory.spectralObjectMappingCone C).precomp diagram).mapHomologicalFunctor
    (HomotopyCategory.homologyFunctor C c 0)

private abbrev bridgeIso : Y ≅ nativeSpectralObject :=
  CategoryTheory.Abelian.SpectralObject.ofMonicComplexDiagramMappingConeIso
    diagram (fun f => diagram_mono f)

private abbrev nativeConeIntervalClass :
    A ⟶ (nativeSpectralObject.H (-1)).obj (mk₁ f12) :=
  rawConeClass ≫ (HomotopyCategory.homologyFunctorFactors C c (-1)).inv.app rawCone

-- The quotient class already existed above, from epsilon and the actual cokernel
-- projection. It is not defined by applying the bridge to the cone class.
private theorem bridge_maps_raw_to_independent_quotient :
    nativeConeIntervalClass ≫ (bridgeIso.inv.hom (-1)).app (mk₁ f12) =
      factoryCycleClass := by
  let e : (nativeSpectralObject.H (-1)).obj (mk₁ f12) ≅ rawCone.homology (-1) :=
    (HomotopyCategory.homologyFunctorFactors C c (-1)).app rawCone
  have he : nativeConeIntervalClass ≫ e.hom = rawConeClass := by
    change (rawConeClass ≫ e.inv) ≫ e.hom = rawConeClass
    exact (Category.assoc rawConeClass e.inv e.hom).trans
      ((congrArg (fun m : rawCone.homology (-1) ⟶ rawCone.homology (-1) =>
        rawConeClass ≫ m) e.inv_hom_id).trans (Category.comp_id rawConeClass))
  have hb : (bridgeIso.inv.hom (-1)).app (mk₁ f12) =
      e.hom ≫ HomologicalComplex.homologyMap
        (CochainComplex.mappingCone.descShortComplex S) (-1) := by
    exact CategoryTheory.Abelian.SpectralObject.ofMonicComplexDiagramMappingConeIso_inv_hom_app
      diagram (fun f => diagram_mono f) (-1) (mk₁ f12)
  calc
    _ = nativeConeIntervalClass ≫ (e.hom ≫ HomologicalComplex.homologyMap
          (CochainComplex.mappingCone.descShortComplex S) (-1)) :=
      congrArg (fun m : (nativeSpectralObject.H (-1)).obj (mk₁ f12) ⟶ Q.homology (-1) =>
        nativeConeIntervalClass ≫ m) hb
    _ = rawConeClass ≫ HomologicalComplex.homologyMap
          (CochainComplex.mappingCone.descShortComplex S) (-1) :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (fun m : A ⟶ rawCone.homology (-1) => m ≫
          HomologicalComplex.homologyMap (CochainComplex.mappingCone.descShortComplex S) (-1)) he)
    _ = factoryCycleClass := rawCone_to_quotient_class

example : nativeConeIntervalClass ≫ (bridgeIso.inv.hom (-1)).app (mk₁ f12) =
    factoryCycleClass := bridge_maps_raw_to_independent_quotient

private theorem bridge_native_boundary_coordinate :
    nativeConeIntervalClass ≫ nativeSpectralObject.δ f01 f12 (-1) 0 (by rfl) ≫
      (bridgeIso.inv.hom 0).app (mk₁ f01) ≫
        lowerFactoryIso.inv ≫ lowerHomologyIso.hom = 2 • 𝟙 A := by
  have hc : nativeSpectralObject.δ f01 f12 (-1) 0 (by rfl) ≫
      (bridgeIso.inv.hom 0).app (mk₁ f01) =
    (bridgeIso.inv.hom (-1)).app (mk₁ f12) ≫ Y.δ f01 f12 (-1) 0 (by rfl) :=
    CategoryTheory.Abelian.SpectralObject.ofMonicComplexDiagramMappingConeIso_inv_δ
      diagram (fun f => diagram_mono f) f01 f12 (-1) 0 (by rfl)
  have h := congrArg
    (fun m : (nativeSpectralObject.H (-1)).obj (mk₁ f12) ⟶ (Y.H 0).obj (mk₁ f01) =>
      nativeConeIntervalClass ≫ m ≫ lowerFactoryIso.inv ≫ lowerHomologyIso.hom) hc
  calc
    _ = (nativeConeIntervalClass ≫ (bridgeIso.inv.hom (-1)).app (mk₁ f12)) ≫
        Y.δ f01 f12 (-1) 0 (by rfl) ≫ lowerFactoryIso.inv ≫ lowerHomologyIso.hom := by
      simpa only [Category.assoc] using h
    _ = factoryCycleClass ≫ Y.δ f01 f12 (-1) 0 (by rfl) ≫
        lowerFactoryIso.inv ≫ lowerHomologyIso.hom :=
      congrArg (fun m : A ⟶ Q.homology (-1) =>
        m ≫ Y.δ f01 f12 (-1) 0 (by rfl) ≫ lowerFactoryIso.inv ≫ lowerHomologyIso.hom)
          bridge_maps_raw_to_independent_quotient
    _ = 2 • 𝟙 A := factory_boundary_coordinate

example : (nativeConeIntervalClass ≫ nativeSpectralObject.δ f01 f12 (-1) 0 (by rfl) ≫
    (bridgeIso.inv.hom 0).app (mk₁ f01) ≫ lowerFactoryIso.inv ≫ lowerHomologyIso.hom).hom
      (1 : R) = (2 : R) := by
  rw [bridge_native_boundary_coordinate]
  rfl

example : (nativeConeIntervalClass ≫ nativeSpectralObject.δ f01 f12 (-1) 0
    (by rfl)).hom (1 : R) ≠ 0 := by
  intro hz
  let post := (bridgeIso.inv.hom 0).app (mk₁ f01) ≫
    lowerFactoryIso.inv ≫ lowerHomologyIso.hom
  have h := congrArg (fun m : A ⟶ A => m.hom (1 : R)) bridge_native_boundary_coordinate
  change post.hom ((nativeConeIntervalClass ≫
    nativeSpectralObject.δ f01 f12 (-1) 0 (by rfl)).hom (1 : R)) = (2 : R) at h
  rw [hz, map_zero] at h
  exact (by decide : (0 : R) ≠ 2) h

end FilteredKoszulModel
