/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplexCoefficientChange
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A torsion boundary under exact change of coefficients

The coefficient functor forgets the integer-module structure and retains the underlying
abelian group. The complex is the mapping cone of multiplication by two on the degree-zero
single complex with coefficient ZMod 6. Its target single complex is a genuine monic
filtration piece. The quotient unit is a cycle, and its connecting class has coordinate
two. The coefficient comparison transports this nonzero boundary to the group-valued
spectral object. Scalar minus one changes the coordinate to four, while scalar three
kills it. All complexes, monicity, quotient exactness and cycle coordinates are constructed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CategoryTheory.ComposableArrows CategoryTheory.Abelian.SpectralObject
open scoped ZeroObject

namespace FilteredCoefficientChangeTorsionTests

private abbrev R := ZMod 6
private abbrev C := ModuleCat.{0} ℤ
private abbrev A : C := ModuleCat.of ℤ R
private abbrev J : CochainComplex C ℤ :=
  (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj A
private abbrev e₀ : J.X 0 ≅ A :=
  HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A
private abbrev φ : J ⟶ J :=
  (HomologicalComplex.single C (ComplexShape.up ℤ) 0).map ((2 : ℤ) • 𝟙 A)
private abbrev K : CochainComplex C ℤ := CochainComplex.mappingCone φ
private abbrev inclusion : J ⟶ K := CochainComplex.mappingCone.inr φ
private abbrev Q : CochainComplex C ℤ := cokernel inclusion
private abbrev π : K ⟶ Q := cokernel.π inclusion

private instance : Mono inclusion := by
  exact HomologicalComplex.mono_of_mono_f inclusion
    (fun n => mono_of_mono_fac (CochainComplex.mappingCone.inr_f_snd_v φ n))

private abbrev O : CochainComplex C ℤ := 0
private abbrev diagram : Fin 3 ⥤ CochainComplex C ℤ := mk₂ (0 : O ⟶ J) inclusion
private abbrev f₀₁ : (0 : Fin 3) ⟶ 1 := homOfLE (by decide)
private abbrev f₁₂ : (1 : Fin 3) ⟶ 2 := homOfLE (by decide)

private theorem diagram_mono : ∀ {i j : Fin 3} (f : i ⟶ j), Mono (diagram.map f) := by
  intro i j f
  fin_cases i <;> fin_cases j
  · have hf : f = 𝟙 (0 : Fin 3) := Subsingleton.elim _ _
    have hm : diagram.map f = 𝟙 (diagram.obj (0 : Fin 3)) :=
      (congrArg diagram.map hf).trans (diagram.map_id (0 : Fin 3))
    exact hm.symm ▸ (inferInstance : Mono (𝟙 (diagram.obj (0 : Fin 3))))
  · have hf : f = f₀₁ := Subsingleton.elim _ _
    rw [hf]
    change Mono (0 : O ⟶ J)
    infer_instance
  · have hf : f = f₀₁ ≫ f₁₂ := Subsingleton.elim _ _
    rw [hf, diagram.map_comp]
    change Mono ((0 : O ⟶ J) ≫ inclusion)
    infer_instance
  · have h := leOfHom f
    norm_num at h
  · have hf : f = 𝟙 (1 : Fin 3) := Subsingleton.elim _ _
    have hm : diagram.map f = 𝟙 (diagram.obj (1 : Fin 3)) :=
      (congrArg diagram.map hf).trans (diagram.map_id (1 : Fin 3))
    exact hm.symm ▸ (inferInstance : Mono (𝟙 (diagram.obj (1 : Fin 3))))
  · have hf : f = f₁₂ := Subsingleton.elim _ _
    rw [hf]
    change Mono inclusion
    infer_instance
  · have h := leOfHom f
    norm_num at h
  · have h := leOfHom f
    norm_num at h
  · have hf : f = 𝟙 (2 : Fin 3) := Subsingleton.elim _ _
    have hm : diagram.map f = 𝟙 (diagram.obj (2 : Fin 3)) :=
      (congrArg diagram.map hf).trans (diagram.map_id (2 : Fin 3))
    exact hm.symm ▸ (inferInstance : Mono (𝟙 (diagram.obj (2 : Fin 3))))

private abbrev X := ofMonicComplexDiagram diagram diagram_mono

private abbrev S : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk inclusion π (cokernel.condition inclusion)

private theorem hS : S.ShortExact :=
  { exact := ShortComplex.exact_cokernel inclusion }

private abbrev ε : A ⟶ K.X (-1) :=
  e₀.inv ≫ (CochainComplex.mappingCone.inl φ).v 0 (-1) (by decide)
private abbrev lowerRepresentative : A ⟶ J.X 0 := ((2 : ℤ) • 𝟙 A) ≫ e₀.inv
private abbrev quotientRepresentative : A ⟶ Q.X (-1) := ε ≫ π.f (-1)

private theorem ε_boundary : ε ≫ K.d (-1) 0 = lowerRepresentative ≫ inclusion.f 0 := by
  have hd : J.d 0 1 = 0 := by simp
  have h := CochainComplex.mappingCone.inl_v_d φ 0 (-1) 1 (by decide) (by decide)
  rw [hd, zero_comp, sub_zero] at h
  have hφ : e₀.inv ≫ φ.f 0 = ((2 : ℤ) • 𝟙 A) ≫ e₀.inv := by
    have hm := HomologicalComplex.single_map_f_self (V := C) (c := ComplexShape.up ℤ) 0
      ((2 : ℤ) • 𝟙 A)
    change φ.f 0 = e₀.hom ≫ ((2 : ℤ) • 𝟙 A) ≫ e₀.inv at hm
    calc
      _ = e₀.inv ≫ (e₀.hom ≫ ((2 : ℤ) • 𝟙 A) ≫ e₀.inv) :=
        congrArg (fun f => e₀.inv ≫ f) hm
      _ = _ := e₀.inv_hom_id_assoc _
  calc
    _ = e₀.inv ≫
        ((CochainComplex.mappingCone.inl φ).v 0 (-1) (by decide) ≫ K.d (-1) 0) :=
      Category.assoc _ _ _
    _ = e₀.inv ≫ (φ.f 0 ≫ inclusion.f 0) := congrArg (fun q => e₀.inv ≫ q) h
    _ = (e₀.inv ≫ φ.f 0) ≫ inclusion.f 0 := (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun q => q ≫ inclusion.f 0) hφ

private theorem quotientRepresentative_closed : quotientRepresentative ≫ Q.d (-1) 0 = 0 := by
  have hz : inclusion.f 0 ≫ π.f 0 = 0 :=
    HomologicalComplex.congr_hom (cokernel.condition inclusion) 0
  calc
    _ = ε ≫ (π.f (-1) ≫ Q.d (-1) 0) := Category.assoc _ _ _
    _ = ε ≫ (K.d (-1) 0 ≫ π.f 0) :=
      congrArg (fun q => ε ≫ q) (π.comm (-1) 0)
    _ = (ε ≫ K.d (-1) 0) ≫ π.f 0 := (Category.assoc _ _ _).symm
    _ = (lowerRepresentative ≫ inclusion.f 0) ≫ π.f 0 :=
      congrArg (fun q => q ≫ π.f 0) ε_boundary
    _ = lowerRepresentative ≫ (inclusion.f 0 ≫ π.f 0) := Category.assoc _ _ _
    _ = 0 := by rw [hz, comp_zero]

private abbrev quotientClass : A ⟶ Q.homology (-1) :=
  Q.liftCycles quotientRepresentative 0 (by simp) quotientRepresentative_closed ≫
    Q.homologyπ (-1)
private abbrev lowerHomologyIso : J.homology 0 ≅ A :=
  HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 A
private abbrev lowerCycle : A ⟶ J.cycles 0 :=
  J.liftCycles lowerRepresentative 1 (by simp) (by simp)

private theorem lowerCycle_coordinate :
    lowerCycle ≫ (HomologicalComplex.singleObjCyclesSelfIso
      (ComplexShape.up ℤ) 0 A).hom = (2 : ℤ) • 𝟙 A := by
  let e := HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) 0 A
  have h : lowerCycle = ((2 : ℤ) • 𝟙 A) ≫ e.inv := by
    apply (cancel_mono (J.iCycles 0)).1
    calc
      lowerCycle ≫ J.iCycles 0 = lowerRepresentative := J.liftCycles_i _ _ _ _
      _ = ((2 : ℤ) • 𝟙 A) ≫ (e.inv ≫ J.iCycles 0) := by
        rw [HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles]
      _ = (((2 : ℤ) • 𝟙 A) ≫ e.inv) ≫ J.iCycles 0 := (Category.assoc _ _ _).symm
  rw [h, Category.assoc, e.inv_hom_id, Category.comp_id]

private theorem boundary_coordinate :
    quotientClass ≫ hS.δ (-1) 0 (by decide) ≫ lowerHomologyIso.hom =
      (2 : ℤ) • 𝟙 A := by
  have h := hS.δ_eq (-1) 0 (by decide)
    quotientRepresentative quotientRepresentative_closed ε rfl
    lowerRepresentative ε_boundary.symm 1 (by simp)
  change quotientClass ≫ hS.δ (-1) 0 (by decide) = lowerCycle ≫ J.homologyπ 0 at h
  rw [← Category.assoc, h, Category.assoc,
    HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom]
  exact lowerCycle_coordinate

example : (quotientClass ≫ hS.δ (-1) 0 (by decide) ≫ lowerHomologyIso.hom)
    (1 : R) = (2 : R) := by
  rw [boundary_coordinate]
  change (2 : ℤ) • (1 : R) = (2 : R)
  norm_num

example : quotientClass ≠ 0 := by
  intro h
  have hv := congrArg (fun f : A ⟶ A => f (1 : R)) boundary_coordinate
  rw [h, zero_comp] at hv
  change (0 : R) = (2 : ℤ) • (1 : R) at hv
  have hvalue : (2 : ℤ) • (1 : ZMod 6) = (2 : ZMod 6) := by decide
  have h02 : (0 : ZMod 6) = 2 := hv.trans hvalue
  exact (by decide : (0 : ZMod 6) ≠ 2) h02

private abbrev triple := mk₂ f₀₁ f₁₂
private abbrev T := intervalQuotientSequence diagram triple
private theorem hT : T.ShortExact := intervalQuotientSequence_shortExact diagram diagram_mono triple
private abbrev p₀ : J ⟶ T.X₁ := cokernel.π (diagram.map f₀₁)
private abbrev pK : K ⟶ T.X₂ := cokernel.π (diagram.map (f₀₁ ≫ f₁₂))

private instance : IsIso p₀ := cokernel.π_of_zero (by rfl)

private abbrev quotientSequenceMap : S ⟶ T :=
  { τ₁ := p₀
    τ₂ := pK
    τ₃ := 𝟙 Q
    comm₁₂ := by
      have hcomp : diagram.map (f₀₁ ≫ f₁₂) = diagram.map f₀₁ ≫ inclusion :=
        diagram.map_comp f₀₁ f₁₂
      have w : diagram.map f₀₁ ≫ inclusion = 𝟙 O ≫ diagram.map (f₀₁ ≫ f₁₂) :=
        hcomp.symm.trans (Category.id_comp _).symm
      change cokernel.π (diagram.map f₀₁) ≫
          cokernel.map (diagram.map f₀₁) (diagram.map (f₀₁ ≫ f₁₂))
            (𝟙 O) inclusion w = inclusion ≫ cokernel.π (diagram.map (f₀₁ ≫ f₁₂))
      exact cokernel.π_desc _ _ _
    comm₂₃ := by
      have hcomp : diagram.map (f₀₁ ≫ f₁₂) = diagram.map f₀₁ ≫ inclusion :=
        diagram.map_comp f₀₁ f₁₂
      have w : diagram.map (f₀₁ ≫ f₁₂) ≫ 𝟙 K = diagram.map f₀₁ ≫ inclusion :=
        (Category.comp_id _).trans hcomp
      change cokernel.π (diagram.map (f₀₁ ≫ f₁₂)) ≫
          cokernel.map (diagram.map (f₀₁ ≫ f₁₂)) inclusion
            (diagram.map f₀₁) (𝟙 K) w = π ≫ 𝟙 Q
      have hz : diagram.map (f₀₁ ≫ f₁₂) ≫ (𝟙 K ≫ cokernel.π inclusion) = 0 :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (fun f => f ≫ cokernel.π inclusion) w).trans
            ((Category.assoc _ _ _).trans
              ((congrArg (fun f => diagram.map f₀₁ ≫ f)
                (cokernel.condition inclusion)).trans comp_zero)))
      have h := cokernel.π_desc (diagram.map (f₀₁ ≫ f₁₂))
        ((𝟙 K) ≫ cokernel.π inclusion) hz
      exact h.trans ((Category.id_comp π).trans (Category.comp_id π).symm) }

private theorem factory_boundary :
    hS.δ (-1) 0 (by decide) ≫ HomologicalComplex.homologyMap p₀ 0 =
      X.δ f₀₁ f₁₂ (-1) 0 (by decide) := by
  have h := HomologicalComplex.HomologySequence.δ_naturality
    quotientSequenceMap hS hT (-1) 0 (by decide)
  change hS.δ (-1) 0 (by decide) ≫ HomologicalComplex.homologyMap p₀ 0 =
    HomologicalComplex.homologyMap (𝟙 Q) (-1) ≫ X.δ f₀₁ f₁₂ (-1) 0 (by decide) at h
  rw [HomologicalComplex.homologyMap_id] at h
  exact h.trans (Category.id_comp (X.δ f₀₁ f₁₂ (-1) 0 (by decide)))

private abbrev lowerDecode : (X.H 0).obj (mk₁ f₀₁) ⟶ A :=
  (asIso (HomologicalComplex.homologyMap p₀ 0)).inv ≫ lowerHomologyIso.hom

private theorem factory_coordinate :
    quotientClass ≫ X.δ f₀₁ f₁₂ (-1) 0 (by decide) ≫ lowerDecode = (2 : ℤ) • 𝟙 A := by
  let e : J.homology 0 ≅ T.X₁.homology 0 :=
    asIso (HomologicalComplex.homologyMap p₀ 0)
  let dX : Q.homology (-1) ⟶ T.X₁.homology 0 :=
    X.δ f₀₁ f₁₂ (-1) 0 (by decide)
  let dS : Q.homology (-1) ⟶ J.homology 0 := hS.δ (-1) 0 (by decide)
  have hfactory : dS ≫ e.hom = dX := factory_boundary
  have h : X.δ f₀₁ f₁₂ (-1) 0 (by decide) ≫ e.inv = hS.δ (-1) 0 (by decide) := by
    change dX ≫ e.inv = dS
    apply (cancel_mono e.hom).1
    calc
      (dX ≫ e.inv) ≫ e.hom = dX :=
        (Category.assoc _ _ _).trans
          ((congrArg (fun f : T.X₁.homology 0 ⟶ T.X₁.homology 0 => dX ≫ f)
            e.inv_hom_id).trans (Category.comp_id _))
      _ = dS ≫ e.hom := hfactory.symm
  have hd : dX ≫ e.inv = dS := h
  change quotientClass ≫ dX ≫ (e.inv ≫ lowerHomologyIso.hom) = (2 : ℤ) • 𝟙 A
  calc
    _ = quotientClass ≫ (dX ≫ e.inv) ≫ lowerHomologyIso.hom :=
      congrArg (fun f : Q.homology (-1) ⟶ A => quotientClass ≫ f)
        (Category.assoc dX e.inv lowerHomologyIso.hom).symm
    _ = quotientClass ≫ dS ≫ lowerHomologyIso.hom :=
      congrArg (fun f : Q.homology (-1) ⟶ J.homology 0 =>
        quotientClass ≫ f ≫ lowerHomologyIso.hom) hd
    _ = _ := boundary_coordinate

example : (quotientClass ≫ X.δ f₀₁ f₁₂ (-1) 0 (by decide) ≫ lowerDecode)
    (1 : R) = (2 : R) := by
  rw [factory_coordinate]
  change (2 : ℤ) • (1 : R) = (2 : R)
  norm_num

private abbrev U : C ⥤ AddCommGrpCat.{0} := forget₂ C AddCommGrpCat
private instance : U.PreservesHomology := by infer_instance
private abbrev FU := U.mapHomologicalComplex (ComplexShape.up ℤ)
private abbrev Y := ofMonicComplexDiagram (diagram ⋙ FU)
  (fun f => mapMonicComplexDiagram_mono U diagram diagram_mono f)
private abbrev coefficientIso := ofMonicComplexDiagramMapFunctorIso U diagram diagram_mono

private abbrev upperComparison :
    U.obj (Q.homology (-1)) ≅ (Y.H (-1)).obj (mk₁ f₁₂) :=
  (intervalHomologyMapFunctorIso U diagram (-1)).app (mk₁ f₁₂)
private abbrev lowerComparison :
    U.obj ((X.H 0).obj (mk₁ f₀₁)) ≅ (Y.H 0).obj (mk₁ f₀₁) :=
  (intervalHomologyMapFunctorIso U diagram 0).app (mk₁ f₀₁)
private abbrev mappedCycle := U.map quotientClass ≫ upperComparison.hom
private abbrev mappedDecode := lowerComparison.inv ≫ U.map lowerDecode
private abbrev mappedBoundary : U.obj A ⟶ U.obj A :=
  mappedCycle ≫ Y.δ f₀₁ f₁₂ (-1) 0 (by decide) ≫ mappedDecode

private theorem mappedBoundary_formula : mappedBoundary = U.map ((2 : ℤ) • 𝟙 A) := by
  let dX : Q.homology (-1) ⟶ (X.H 0).obj (mk₁ f₀₁) :=
    X.δ f₀₁ f₁₂ (-1) 0 (by decide)
  let dY : (Y.H (-1)).obj (mk₁ f₁₂) ⟶ (Y.H 0).obj (mk₁ f₀₁) :=
    Y.δ f₀₁ f₁₂ (-1) 0 (by decide)
  have h : U.map dX ≫ lowerComparison.hom = upperComparison.hom ≫ dY :=
    coefficientIso.hom.comm (-1) 0 (by decide) f₀₁ f₁₂
  have hc : U.map dX = upperComparison.hom ≫ dY ≫ lowerComparison.inv := by
    have ht := congrArg
      (fun f : U.obj (Q.homology (-1)) ⟶ (Y.H 0).obj (mk₁ f₀₁) =>
        f ≫ lowerComparison.inv) h
    calc
      U.map dX = (U.map dX ≫ lowerComparison.hom) ≫ lowerComparison.inv :=
        ((Category.assoc _ _ _).trans
          ((congrArg (fun f => U.map dX ≫ f) lowerComparison.hom_inv_id).trans
            (Category.comp_id _))).symm
      _ = (upperComparison.hom ≫ dY) ≫ lowerComparison.inv := ht
      _ = _ := Category.assoc _ _ _
  change U.map quotientClass ≫ upperComparison.hom ≫ dY ≫
    (lowerComparison.inv ≫ U.map lowerDecode) = _
  calc
    _ = U.map quotientClass ≫
        (upperComparison.hom ≫ dY ≫ lowerComparison.inv) ≫ U.map lowerDecode := by
      simp only [Category.assoc]
    _ = U.map quotientClass ≫ U.map dX ≫ U.map lowerDecode :=
      congrArg (fun f => U.map quotientClass ≫ f ≫ U.map lowerDecode) hc.symm
    _ = U.map (quotientClass ≫ (dX ≫ lowerDecode)) :=
      (congrArg (fun f => U.map quotientClass ≫ f)
        (U.map_comp dX lowerDecode).symm).trans
          (U.map_comp quotientClass (dX ≫ lowerDecode)).symm
    _ = _ := U.congr_map factory_coordinate

example : mappedBoundary (1 : R) = (2 : R) := by
  rw [mappedBoundary_formula]
  change (2 : ℤ) • (1 : R) = (2 : R)
  norm_num

example : mappedBoundary ≠ 0 := by
  intro h
  have hv := congrArg (fun f : U.obj A ⟶ U.obj A => f (1 : R)) h
  rw [mappedBoundary_formula] at hv
  change (2 : ℤ) • (1 : R) = (0 : R) at hv
  have hvalue : (2 : ℤ) • (1 : ZMod 6) = (2 : ZMod 6) := by decide
  have h20 : (2 : ZMod 6) = 0 := hvalue.symm.trans hv
  exact (by decide : (2 : ZMod 6) ≠ 0) h20

example : mappedCycle ≠ 0 := by
  intro h
  have hv : mappedBoundary = 0 := by simp only [mappedBoundary, h, zero_comp]
  have h1 := congrArg (fun f : U.obj A ⟶ U.obj A => f (1 : R)) hv
  rw [mappedBoundary_formula] at h1
  change (2 : ℤ) • (1 : R) = (0 : R) at h1
  have hvalue : (2 : ℤ) • (1 : ZMod 6) = (2 : ZMod 6) := by decide
  have h20 : (2 : ZMod 6) = 0 := hvalue.symm.trans h1
  exact (by decide : (2 : ZMod 6) ≠ 0) h20

private abbrev coefficientAction (a : ℤ) : U ⟶ U :=
  (ModuleCat.smulNatTrans ℤ a).asHom

example (a : ℤ) :
    ((coefficientAction a).coefficientChangeSpectralObject (Fin 3)).app X ≫ coefficientIso.hom =
      coefficientIso.hom ≫ ofMonicComplexDiagramMap
        (fun f => mapMonicComplexDiagram_mono U diagram diagram_mono f)
        (fun f => mapMonicComplexDiagram_mono U diagram diagram_mono f)
        (Functor.whiskerLeft diagram
          (NatTrans.mapHomologicalComplex (coefficientAction a) (ComplexShape.up ℤ))) :=
  ofMonicComplexDiagramMapFunctorIso_naturality_coefficient U
    (coefficientAction a) diagram diagram_mono

private abbrev adjustedBoundary (a : ℤ) : U.obj A ⟶ U.obj A :=
  U.map quotientClass ≫
    ((((coefficientAction a).coefficientChangeSpectralObject (Fin 3)).app X).hom (-1)).app
      (mk₁ f₁₂) ≫
      upperComparison.hom ≫ Y.δ f₀₁ f₁₂ (-1) 0 (by decide) ≫ mappedDecode

private theorem adjustedBoundary_formula (a : ℤ) :
    adjustedBoundary a = (coefficientAction a).app A ≫ U.map ((2 : ℤ) • 𝟙 A) := by
  let γ := coefficientAction a
  let suffix : U.obj (Q.homology (-1)) ⟶ U.obj A :=
    upperComparison.hom ≫ Y.δ f₀₁ f₁₂ (-1) 0 (by decide) ≫ mappedDecode
  have hsuffix : U.map quotientClass ≫ suffix = mappedBoundary := by
    change U.map quotientClass ≫
      (upperComparison.hom ≫ Y.δ f₀₁ f₁₂ (-1) 0 (by decide) ≫ mappedDecode) =
      (U.map quotientClass ≫ upperComparison.hom) ≫
        Y.δ f₀₁ f₁₂ (-1) 0 (by decide) ≫ mappedDecode
    simp only [Category.assoc]
  have hγ : U.map quotientClass ≫ γ.app (Q.homology (-1)) =
      γ.app A ≫ U.map quotientClass := γ.naturality quotientClass
  change U.map quotientClass ≫ γ.app (Q.homology (-1)) ≫ suffix =
    γ.app A ≫ U.map ((2 : ℤ) • 𝟙 A)
  calc
    _ = (U.map quotientClass ≫ γ.app (Q.homology (-1))) ≫ suffix :=
      (Category.assoc _ _ _).symm
    _ = (γ.app A ≫ U.map quotientClass) ≫ suffix := congrArg (fun q => q ≫ suffix) hγ
    _ = γ.app A ≫ (U.map quotientClass ≫ suffix) := Category.assoc _ _ _
    _ = γ.app A ≫ mappedBoundary := congrArg (fun f => γ.app A ≫ f) hsuffix
    _ = _ := congrArg (fun q => γ.app A ≫ q) mappedBoundary_formula

example : adjustedBoundary (-1) (1 : R) = (4 : R) := by
  rw [adjustedBoundary_formula]
  change (2 : ℤ) • ((-1 : ℤ) • (1 : ZMod 6)) = (4 : ZMod 6)
  decide

example : adjustedBoundary (-1) ≠ 0 := by
  intro h
  have hv := congrArg (fun f : U.obj A ⟶ U.obj A => f (1 : R)) h
  rw [adjustedBoundary_formula] at hv
  change (2 : ℤ) • ((-1 : ℤ) • (1 : R)) = (0 : R) at hv
  have hvalue : (2 : ℤ) • ((-1 : ℤ) • (1 : ZMod 6)) = (4 : ZMod 6) := by decide
  have h40 : (4 : ZMod 6) = 0 := hvalue.symm.trans hv
  exact (by decide : (4 : ZMod 6) ≠ 0) h40

example : adjustedBoundary 3 = 0 := by
  rw [adjustedBoundary_formula]
  ext x
  change (2 : ℤ) • ((3 : ℤ) • (x : R)) = (0 : R)
  rw [smul_smul]
  change (6 : ℤ) • (x : ZMod 6) = 0
  have hz (y : ZMod 6) : (6 : ℤ) • y = 0 := by
    rw [zsmul_eq_mul]
    have hc : ((6 : ℤ) : ZMod 6) = 0 := by decide
    exact (congrArg (fun a : ZMod 6 => a * y) hc).trans (zero_mul y)
  exact hz (x : ZMod 6)

example : (U.map ((2 : ℤ) • 𝟙 A)) (1 : R) ≠ (U.map ((-2 : ℤ) • 𝟙 A)) (1 : R) := by
  change (2 : ℤ) • (1 : ZMod 6) ≠ (-2 : ℤ) • (1 : ZMod 6)
  decide



-- The identity comparison is applied to the independently constructed quotient class.
private abbrev identityCoefficientBoundary : A ⟶ A :=
  quotientClass ≫
    ((((Functor.coefficientChangeSpectralObjectIdIso C (Fin 3)).hom.app X).hom (-1)).app
      (mk₁ f₁₂)) ≫ X.δ f₀₁ f₁₂ (-1) 0 (by decide) ≫ lowerDecode

private lemma identityCoefficientBoundary_formula :
    identityCoefficientBoundary = (2 : ℤ) • 𝟙 A := by
  change quotientClass ≫ 𝟙 _ ≫ X.δ f₀₁ f₁₂ (-1) 0 (by decide) ≫ lowerDecode = _
  rw [Category.id_comp]
  exact factory_coordinate

example : identityCoefficientBoundary (1 : R) = (2 : R) := by
  rw [identityCoefficientBoundary_formula]
  change (2 : ℤ) • (1 : R) = (2 : R)
  norm_num

-- Both concrete coefficient functors are exact; the second changes the carrier to ULift.
private abbrev V : AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
  AddCommGrpCat.uliftFunctor.{0, 0}

private instance liftedCoefficientHomology : V.PreservesHomology := by infer_instance

example : (U ⋙ V).PreservesHomology := by infer_instance

private abbrev compositeCoefficientIso :=
  Functor.coefficientChangeSpectralObjectCompIso U V (Fin 3)

private abbrev compositeCoefficientObject :=
  (U.coefficientChangeSpectralObject (Fin 3) ⋙
    V.coefficientChangeSpectralObject (Fin 3)).obj X

private abbrev compositeCoefficientBoundary : V.obj (U.obj A) ⟶ V.obj (U.obj A) :=
  (U ⋙ V).map quotientClass ≫
    (((compositeCoefficientIso.hom.app X).hom (-1)).app (mk₁ f₁₂)) ≫
      compositeCoefficientObject.δ f₀₁ f₁₂ (-1) 0 (by decide) ≫
        V.map (U.map lowerDecode)

private lemma compositeCoefficientBoundary_formula :
    compositeCoefficientBoundary = V.map (U.map ((2 : ℤ) • 𝟙 A)) := by
  let dX := X.δ f₀₁ f₁₂ (-1) 0 (by decide)
  have hU : U.map quotientClass ≫ U.map dX ≫ U.map lowerDecode =
      U.map ((2 : ℤ) • 𝟙 A) := by
    calc
      _ = U.map (quotientClass ≫ (dX ≫ lowerDecode)) :=
        (congrArg (fun f => U.map quotientClass ≫ f)
          (U.map_comp dX lowerDecode).symm).trans
            (U.map_comp quotientClass (dX ≫ lowerDecode)).symm
      _ = _ := U.congr_map factory_coordinate
  change V.map (U.map quotientClass) ≫ 𝟙 _ ≫
    V.map (U.map dX) ≫ V.map (U.map lowerDecode) = _
  rw [Category.id_comp]
  calc
    _ = V.map (U.map quotientClass ≫ (U.map dX ≫ U.map lowerDecode)) :=
      (congrArg (fun f => V.map (U.map quotientClass) ≫ f)
        (V.map_comp (U.map dX) (U.map lowerDecode)).symm).trans
          (V.map_comp (U.map quotientClass) (U.map dX ≫ U.map lowerDecode)).symm
    _ = _ := V.congr_map hU

example : (compositeCoefficientBoundary (ULift.up (1 : R))).down = (2 : R) := by
  rw [compositeCoefficientBoundary_formula]
  change (2 : ℤ) • (1 : R) = (2 : R)
  norm_num

-- Scalar minus one is a genuinely nonidentity natural isomorphism of coefficients.
private def negativeCoefficientIso : U ≅ U where
  hom := coefficientAction (-1)
  inv := coefficientAction (-1)
  hom_inv_id := by
    have h : ModuleCat.smulNatTrans ℤ (-1) * ModuleCat.smulNatTrans ℤ (-1) =
        (1 : End U) := by
      rw [← map_mul]
      norm_num
    exact congrArg (fun f : End U => f.asHom) h
  inv_hom_id := by
    have h : ModuleCat.smulNatTrans ℤ (-1) * ModuleCat.smulNatTrans ℤ (-1) =
        (1 : End U) := by
      rw [← map_mul]
      norm_num
    exact congrArg (fun f : End U => f.asHom) h

private abbrev isomorphicCoefficientBoundary : U.obj A ⟶ U.obj A :=
  U.map quotientClass ≫
    ((((NatIso.coefficientChangeSpectralObject negativeCoefficientIso (Fin 3)).hom.app X).hom
      (-1)).app (mk₁ f₁₂)) ≫ upperComparison.hom ≫
        Y.δ f₀₁ f₁₂ (-1) 0 (by decide) ≫ mappedDecode

example : isomorphicCoefficientBoundary (1 : R) = (4 : R) := by
  have hBoundary : isomorphicCoefficientBoundary = adjustedBoundary (-1) := rfl
  rw [hBoundary, adjustedBoundary_formula]
  change (2 : ℤ) • ((-1 : ℤ) • (1 : R)) = (4 : R)
  decide

-- The actual connecting class enters an E-page through cycles and homology projection.
private abbrev connectingClass : A ⟶ (X.H 0).obj (mk₁ f₀₁) :=
  quotientClass ≫ X.δ f₀₁ f₁₂ (-1) 0 (by decide)

private lemma connectingClass_coordinate :
    connectingClass ≫ lowerDecode = (2 : ℤ) • 𝟙 A :=
  (Category.assoc quotientClass (X.δ f₀₁ f₁₂ (-1) 0 (by decide)) lowerDecode).trans
    factory_coordinate

private abbrev coefficientObject := (U.coefficientChangeSpectralObject (Fin 3)).obj X

private abbrev coefficientEShort : ShortComplex AddCommGrpCat.{0} :=
  coefficientObject.shortComplex (𝟙 (0 : Fin 3)) f₀₁ (𝟙 (1 : Fin 3))
    (-1) 0 1 (by decide) (by decide)

private lemma coefficientEShort_f_zero : coefficientEShort.f = 0 :=
  coefficientObject.δ_eq_zero_of_isIso₂ f₀₁ (𝟙 (1 : Fin 3)) inferInstance
    (-1) 0 (by decide)

private lemma coefficientEShort_g_zero : coefficientEShort.g = 0 :=
  coefficientObject.δ_eq_zero_of_isIso₁ (𝟙 (0 : Fin 3)) f₀₁ inferInstance
    0 1 (by decide)

private abbrev rawECycles : U.obj A ⟶ coefficientEShort.cycles :=
  let k : U.obj A ⟶ coefficientEShort.X₂ := U.map connectingClass
  coefficientEShort.liftCycles k
    ((congrArg (fun g : coefficientEShort.X₂ ⟶ coefficientEShort.X₃ => k ≫ g)
      coefficientEShort_g_zero).trans comp_zero)

private abbrev rawEClass : U.obj A ⟶ coefficientEShort.homology :=
  rawECycles ≫ coefficientEShort.homologyπ

private abbrev rawEDecodeH : coefficientEShort.homology ⟶ U.obj ((X.H 0).obj (mk₁ f₀₁)) :=
  (coefficientObject.EIsoH f₀₁ (-1) 0 1 (by decide) (by decide)).hom

private abbrev rawEDecode : coefficientEShort.homology ⟶ U.obj A :=
  rawEDecodeH ≫ U.map lowerDecode

private instance rawEDecodeIsIso : IsIso rawEDecode := by
  let d : (X.H 0).obj (mk₁ f₀₁) ≅ A :=
    (asIso (HomologicalComplex.homologyMap p₀ 0)).symm ≪≫ lowerHomologyIso
  let eH : coefficientEShort.homology ≅ U.obj ((X.H 0).obj (mk₁ f₀₁)) :=
    coefficientObject.EIsoH f₀₁ (-1) 0 1 (by decide) (by decide)
  let eD : coefficientEShort.homology ≅ U.obj A := eH ≪≫ U.mapIso d
  change IsIso eD.hom
  infer_instance

private lemma EProjection_decode :
    coefficientEShort.homologyπ ≫ rawEDecodeH = coefficientEShort.iCycles := by
  let h : coefficientEShort.LeftHomologyData :=
    (coefficientObject.homologyDataIdId f₀₁ (-1) 0 1 (by decide) (by decide)).left
  have hπ := ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom
    (S := coefficientEShort) h
  have hi := ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i (S := coefficientEShort) h
  change coefficientEShort.homologyπ ≫ rawEDecodeH = h.cyclesIso.hom ≫ 𝟙 _ at hπ
  change h.cyclesIso.hom ≫ 𝟙 _ = coefficientEShort.iCycles at hi
  rw [Category.comp_id] at hπ hi
  exact hπ.trans hi

private lemma rawEClass_decodeH : rawEClass ≫ rawEDecodeH = U.map connectingClass := by
  change (rawECycles ≫ coefficientEShort.homologyπ) ≫ rawEDecodeH = _
  rw [Category.assoc, EProjection_decode]
  exact coefficientEShort.liftCycles_i _ _

private lemma rawEClass_coordinate : rawEClass ≫ rawEDecode = U.map ((2 : ℤ) • 𝟙 A) := by
  calc
    _ = (rawEClass ≫ rawEDecodeH) ≫ U.map lowerDecode :=
      (Category.assoc rawEClass rawEDecodeH (U.map lowerDecode)).symm
    _ = U.map connectingClass ≫ U.map lowerDecode :=
      congrArg (fun f => f ≫ U.map lowerDecode) rawEClass_decodeH
    _ = U.map (connectingClass ≫ lowerDecode) := (U.map_comp _ _).symm
    _ = _ := U.congr_map connectingClass_coordinate

private lemma rawEClass_value : (rawEClass ≫ rawEDecode) (1 : R) = (2 : R) := by
  rw [rawEClass_coordinate]
  change (2 : ℤ) • (1 : R) = (2 : R)
  norm_num

example : (rawEClass ≫ rawEDecode) (1 : R) = (2 : R) := rawEClass_value

example : rawEClass (1 : R) ≠ 0 := by
  intro h
  have hz : rawEDecode (rawEClass (1 : R)) = 0 :=
    (congrArg rawEDecode h).trans rawEDecode.hom.map_zero
  have hv : (2 : R) = 0 := rawEClass_value.symm.trans hz
  exact (by decide : (2 : R) ≠ 0) hv

private abbrev coefficientEMap (a : ℤ) : coefficientEShort.homology ⟶
    coefficientEShort.homology :=
  (((coefficientAction a).coefficientChangeSpectralObject (Fin 3)).app X).EMap
    (𝟙 (0 : Fin 3)) f₀₁ (𝟙 (1 : Fin 3)) (-1) 0 1 (by decide) (by decide)

example (a : ℤ) : rawEClass ≫ coefficientEMap a =
    rawEClass ≫
      (mapFunctorEIso X U (𝟙 (0 : Fin 3)) f₀₁ (𝟙 (1 : Fin 3))
        (-1) 0 1 (by decide) (by decide)).hom ≫
          (coefficientAction a).app
            (X.E (𝟙 (0 : Fin 3)) f₀₁ (𝟙 (1 : Fin 3))
              (-1) 0 1 (by decide) (by decide)) ≫
                (mapFunctorEIso X U (𝟙 (0 : Fin 3)) f₀₁ (𝟙 (1 : Fin 3))
                  (-1) 0 1 (by decide) (by decide)).inv := by
  exact congrArg (fun f : coefficientEShort.homology ⟶ coefficientEShort.homology =>
    rawEClass ≫ f)
    (NatTrans.coefficientChangeSpectralObject_EMap (coefficientAction a) (Fin 3) X
      (𝟙 (0 : Fin 3)) f₀₁ (𝟙 (1 : Fin 3)) (-1) 0 1 (by decide) (by decide))

private lemma coefficientEMap_decodeH (a : ℤ) :
    coefficientEMap a ≫ rawEDecodeH =
      rawEDecodeH ≫ (coefficientAction a).app ((X.H 0).obj (mk₁ f₀₁)) := by
  let φ := ((coefficientAction a).coefficientChangeSpectralObject (Fin 3)).app X
  have h := (ShortComplex.LeftHomologyMapData.ofZeros
    (φ.shortComplexMap (𝟙 (0 : Fin 3)) f₀₁ (𝟙 (1 : Fin 3))
      (-1) 0 1 (by decide) (by decide))
    coefficientEShort_f_zero coefficientEShort_g_zero
    coefficientEShort_f_zero coefficientEShort_g_zero).homologyMap_comm
  change coefficientEMap a ≫ rawEDecodeH =
    rawEDecodeH ≫ (coefficientAction a).app ((X.H 0).obj (mk₁ f₀₁)) at h
  exact h

private abbrev coefficientEBoundary (a : ℤ) : U.obj A ⟶ U.obj A :=
  rawEClass ≫ coefficientEMap a ≫ rawEDecode

private lemma coefficientEBoundary_formula (a : ℤ) :
    coefficientEBoundary a = (coefficientAction a).app A ≫ U.map ((2 : ℤ) • 𝟙 A) := by
  let γ := coefficientAction a
  have hn := γ.naturality connectingClass
  have hE := coefficientEMap_decodeH a
  have hc : U.map connectingClass ≫ U.map lowerDecode = U.map ((2 : ℤ) • 𝟙 A) :=
    (U.map_comp connectingClass lowerDecode).symm.trans
      (U.congr_map connectingClass_coordinate)
  change rawEClass ≫ coefficientEMap a ≫ rawEDecodeH ≫ U.map lowerDecode = _
  calc
    _ = rawEClass ≫ (coefficientEMap a ≫ rawEDecodeH) ≫ U.map lowerDecode := by
      simp only [Category.assoc]
    _ = rawEClass ≫ (rawEDecodeH ≫ γ.app ((X.H 0).obj (mk₁ f₀₁))) ≫
        U.map lowerDecode :=
      congrArg (fun f => rawEClass ≫ f ≫ U.map lowerDecode) hE
    _ = (rawEClass ≫ rawEDecodeH) ≫ γ.app ((X.H 0).obj (mk₁ f₀₁)) ≫
        U.map lowerDecode := by simp only [Category.assoc]
    _ = U.map connectingClass ≫ γ.app ((X.H 0).obj (mk₁ f₀₁)) ≫ U.map lowerDecode :=
      congrArg (fun f => f ≫ γ.app ((X.H 0).obj (mk₁ f₀₁)) ≫ U.map lowerDecode)
        rawEClass_decodeH
    _ = (U.map connectingClass ≫ γ.app ((X.H 0).obj (mk₁ f₀₁))) ≫ U.map lowerDecode :=
      (Category.assoc _ _ _).symm
    _ = (γ.app A ≫ U.map connectingClass) ≫ U.map lowerDecode :=
      congrArg (fun f => f ≫ U.map lowerDecode) hn
    _ = γ.app A ≫ (U.map connectingClass ≫ U.map lowerDecode) := Category.assoc _ _ _
    _ = _ := congrArg (fun f => γ.app A ≫ f) hc

private lemma coefficientEBoundary_negative_value :
    coefficientEBoundary (-1) (1 : R) = (4 : R) := by
  rw [coefficientEBoundary_formula]
  change (2 : ℤ) • ((-1 : ℤ) • (1 : R)) = (4 : R)
  decide

example : coefficientEBoundary (-1) (1 : R) = (4 : R) :=
  coefficientEBoundary_negative_value

example : coefficientEMap (-1) (rawEClass (1 : R)) ≠ 0 := by
  intro h
  have hz : coefficientEBoundary (-1) (1 : R) = 0 := by
    change rawEDecode (coefficientEMap (-1) (rawEClass (1 : R))) = 0
    rw [h]
    exact rawEDecode.hom.map_zero
  have hv : (4 : R) = 0 := coefficientEBoundary_negative_value.symm.trans hz
  exact (by decide : (4 : R) ≠ 0) hv

private lemma coefficientEBoundary_three_zero : coefficientEBoundary 3 = 0 := by
  rw [coefficientEBoundary_formula]
  ext x
  change (2 : ℤ) • ((3 : ℤ) • (x : R)) = 0
  rw [smul_smul]
  change (6 : ℤ) • (x : R) = 0
  have hz (y : ZMod 6) : (6 : ℤ) • y = 0 := by
    rw [zsmul_eq_mul]
    have h : ((6 : ℤ) : ZMod 6) = 0 := by decide
    exact (congrArg (fun a : ZMod 6 => a * y) h).trans (zero_mul y)
  exact hz (x : ZMod 6)

example : rawEClass ≫ coefficientEMap 3 = 0 := by
  apply (cancel_mono rawEDecode).1
  have h := coefficientEBoundary_three_zero
  change rawEClass ≫ coefficientEMap 3 ≫ rawEDecode = 0 at h
  simpa only [Category.assoc, zero_comp] using h


-- The extended-integer filtration retains all three pieces of the existing diagram.
private def cutIndex (i : EInt) : Fin 3 :=
  if i ≤ (0 : EInt) then 0 else if i ≤ (1 : EInt) then 1 else 2

private lemma cutIndex_monotone : Monotone cutIndex := by
  intro a b hab
  by_cases ha₀ : a ≤ (0 : EInt)
  · simpa only [cutIndex, ite_eq_left ha₀] using Fin.zero_le (cutIndex b)
  · have hb₀ : ¬ b ≤ (0 : EInt) := fun h => ha₀ (hab.trans h)
    by_cases ha₁ : a ≤ (1 : EInt)
    · by_cases hb₁ : b ≤ (1 : EInt)
      · simpa only [cutIndex, ite_eq_right ha₀, ite_eq_right hb₀,
          ite_eq_left ha₁, ite_eq_left hb₁] using
          (le_rfl : (1 : Fin 3) ≤ 1)
      · simpa only [cutIndex, ite_eq_right ha₀, ite_eq_right hb₀,
          ite_eq_left ha₁, ite_eq_right hb₁] using
          (by decide : (1 : Fin 3) ≤ 2)
    · have hb₁ : ¬ b ≤ (1 : EInt) := fun h => ha₁ (hab.trans h)
      simpa only [cutIndex, ite_eq_right ha₀, ite_eq_right hb₀,
        ite_eq_right ha₁, ite_eq_right hb₁] using
        (le_rfl : (2 : Fin 3) ≤ 2)

private def cutoffFunctor : EInt ⥤ Fin 3 where
  obj := cutIndex
  map f := homOfLE (cutIndex_monotone (leOfHom f))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private abbrev eIntDiagram : EInt ⥤ CochainComplex C ℤ := cutoffFunctor ⋙ diagram

private abbrev eIntInterval : CochainComplex C ℤ :=
  intervalComplex eIntDiagram 0 1 (by decide)

private abbrev eIntProjection : J.X 0 ⟶ eIntInterval.X 0 :=
  (intervalComplexπ eIntDiagram 0 1 (by decide)).f 0

-- The degree-zero unit is formed before the quotient decoder is constructed.
private def rawEIntUnit : J.X 0 := e₀.inv (1 : R)

private def rawEIntQuotientUnit : eIntInterval.X 0 := eIntProjection rawEIntUnit

private abbrev eIntCofork : CokernelCofork (0 : O.X 0 ⟶ J.X 0) :=
  intervalComponentCofork eIntDiagram 0 1 (by decide) 0

private abbrev eIntColimit : IsColimit eIntCofork :=
  intervalComponentIsColimit eIntDiagram 0 1 (by decide) 0

private def eIntDecodeCofork : CokernelCofork (0 : O.X 0 ⟶ J.X 0) :=
  CokernelCofork.ofπ e₀.hom (by simp only [zero_comp])

private abbrev eIntDecode : eIntInterval.X 0 ⟶ A :=
  eIntColimit.desc eIntDecodeCofork

private lemma eIntProjection_decode : eIntProjection ≫ eIntDecode = e₀.hom := by
  have h := eIntColimit.fac eIntDecodeCofork WalkingParallelPair.one
  change eIntProjection ≫ eIntDecode = e₀.hom at h
  exact h

example : eIntCofork.π ≫ eIntDecode = e₀.hom := eIntProjection_decode

private lemma eIntQuotient_unit_value : eIntDecode rawEIntQuotientUnit = (1 : R) := by
  have h := congrArg (fun f : J.X 0 ⟶ A => f rawEIntUnit) eIntProjection_decode
  have hi := congrArg (fun f : A ⟶ A => f (1 : R)) e₀.inv_hom_id
  change e₀.hom (e₀.inv (1 : R)) = (1 : R) at hi
  change eIntDecode rawEIntQuotientUnit = e₀.hom (e₀.inv (1 : R)) at h
  exact h.trans hi

example : eIntDecode rawEIntQuotientUnit = (1 : R) := eIntQuotient_unit_value

example : rawEIntQuotientUnit ≠ 0 := by
  intro h
  have hz : eIntDecode rawEIntQuotientUnit = 0 :=
    (congrArg eIntDecode h).trans eIntDecode.hom.map_zero
  have hv : (1 : R) = 0 := eIntQuotient_unit_value.symm.trans hz
  exact (by decide : (1 : R) ≠ 0) hv

/-- Multiplication by two on ZMod 6 is not assumed monic: only the actual cone inclusion
is needed for the short-exact cokernel sequence. -/
example : (Abelian.cokernelTriangleSequence φ inclusion (φ ≫ inclusion) rfl).ShortExact :=
  Abelian.cokernelTriangleSequence_shortExact φ inclusion (φ ≫ inclusion) rfl

end FilteredCoefficientChangeTorsionTests
