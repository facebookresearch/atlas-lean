/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.EndpointStabilizationCoefficientChange
public import MathlibExt.Algebra.Homology.SpectralObject.KernelGradedFunctor
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Homology.HomotopyCategory.SpectralObject
public import Mathlib.Algebra.Homology.Single

/-!
# Integer coefficients at the two finite-window boundary cuts

The three-cut diagram is `0 ⟶ 0 ⟶ ℤ[0]`. Its mapping-cone
spectral object is transported by the exact forgetful functor from integer
modules to abelian groups. The finite window has left boundary cut `1`
and right boundary cut `2`; the omitted interval groups vanish in the
degrees `1` and `-1`.

The padding, inverse padding and mapped restriction-kernel grade
squares are instantiated on this diagram. A unit is constructed from the
interval and single-complex homology charts. The coefficient action
`id + id` reads `2`, and the same readout is retained through the mapped
kernel-grade square. The grade functor retains coefficient actions `2`
and `3`, their composite `6`, and coefficient composition through universe
lifting.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject

namespace EndpointStabilizationIntegerCoefficient
/-- The category of integer modules in universe zero. -/

private abbrev C := ModuleCat.{0} ℤ
/-- The regular integer module used by the cochain fixture. -/
private abbrev Z : C := ModuleCat.of ℤ ℤ
/-- The exact forgetful functor from integer modules to abelian groups in universe zero. -/
private abbrev F : C ⥤ AddCommGrpCat.{0} := forget₂ C AddCommGrpCat
/-- The zero integer cochain complex. -/
private abbrev O : CochainComplex C ℤ := HomologicalComplex.zero
/-- The integer cochain complex concentrated in degree zero. -/
private abbrev K : CochainComplex C ℤ :=
  (HomologicalComplex.single C (.up ℤ) 0).obj Z
/-- The concrete three-cut cochain diagram 0 → 0 → ℤ[0]. -/
private abbrev diagram : Fin 3 ⥤ CochainComplex C ℤ := mk₂ (0 : O ⟶ O) (0 : O ⟶ K)
/-- The mapping-cone spectral object of the diagram 0 → 0 → ℤ[0], with coefficients in integer modules. -/
private abbrev Y : CategoryTheory.Abelian.SpectralObject C (Fin 3) :=
  ((HomotopyCategory.spectralObjectMappingCone C).precomp diagram).mapHomologicalFunctor
    (HomotopyCategory.homologyFunctor C (.up ℤ) 0)
/-- The middle index morphism 1 → 2 in Fin 3. -/
private abbrev f : (1 : Fin 3) ⟶ 2 := homOfLE (by decide)
/-- The reflexive order at the lower finite-window boundary cut 1. -/
private abbrev h₀₁ : (1 : Fin 3) ≤ 1 := le_rfl
/-- The order from the lower cut 1 to the upper cut 2. -/
private abbrev h₁₂ : (1 : Fin 3) ≤ 2 := by decide
/-- The reflexive order at the upper finite-window boundary cut 2. -/
private abbrev h₂₃ : (2 : Fin 3) ≤ 2 := le_rfl
/-- The mapping cone of the zero-to-zero map at cuts 0 → 1. -/
private abbrev lowerCone : CochainComplex C ℤ :=
  CochainComplex.mappingCone (diagram.map (homOfLE (bot_le : (⊥ : Fin 3) ≤ 1)))
/-- The mapping cone of the zero-to-ℤ[0] map at cuts 1 → 2. -/
private abbrev middleCone : CochainComplex C ℤ := CochainComplex.mappingCone (diagram.map f)
/-- The cone of the zero-to-zero map at cuts 0 → 1 is a zero cochain complex. -/

private theorem lowerCone_isZero : IsZero lowerCone := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.hom_ext
  intro i
  have hi : IsZero (lowerCone.X i) :=
    (CochainComplex.mappingCone.isZero_X_iff _ i).mpr ⟨isZero_zero C, isZero_zero C⟩
  exact hi.eq_of_src _ _
/-- The omitted left interval 0 → 1 of the concrete spectral object has zero cohomology in the required
endpoint degree 1. -/

private theorem leftEndpoint_isZero :
    IsZero ((Y.H 1).obj (mk₁ (homOfLE (bot_le : (⊥ : Fin 3) ≤ 1)))) := by
  change IsZero (((HomotopyCategory.homologyFunctor C (.up ℤ) 0).shift 1).obj
    ((HomotopyCategory.quotient C (.up ℤ)).obj lowerCone))
  exact ((HomotopyCategory.homologyFunctor C (.up ℤ) 0).shift 1).map_isZero
    ((HomotopyCategory.quotient C (.up ℤ)).map_isZero lowerCone_isZero)
/-- The omitted right interval 2 → ⊤ of the concrete spectral object is the identity interval and has
zero cohomology in the required endpoint degree −1. -/

private theorem rightEndpoint_isZero :
    IsZero ((Y.H (-1)).obj (mk₁ (homOfLE (le_top : (2 : Fin 3) ≤ ⊤)))) := by
  have hi : (homOfLE (le_top : (2 : Fin 3) ≤ ⊤)) = 𝟙 (2 : Fin 3) := Subsingleton.elim _ _
  rw [hi]
  exact Y.isZero_H_obj_of_isIso _ (by infer_instance) (-1)
/-- The cone at cuts 1 → 2 in 0 → 0 → ℤ[0] has zero terms in every integer degree i ≠ 0. -/

private theorem middleConeTerm_isZero (i : ℤ) (hi : i ≠ 0) : IsZero (middleCone.X i) :=
  (CochainComplex.mappingCone.isZero_X_iff _ i).mpr
    ⟨isZero_zero C, HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 Z i hi⟩
/-- The degree-zero cohomology of the concrete interval 1 → 2 is canonically isomorphic to ℤ, through
its cone and zero-differential homology charts. -/

private def intervalIso : (Y.H 0).obj (mk₁ f) ≅ Z := by
  let h := ShortComplex.HomologyData.ofZeros (middleCone.sc 0)
    (by change middleCone.d (-1) 0 = 0; exact (middleConeTerm_isZero (-1) (by decide)).eq_of_src _ _)
    (by change middleCone.d 0 1 = 0; exact (middleConeTerm_isZero 1 (by decide)).eq_of_tgt _ _)
  exact (HomotopyCategory.homologyFunctorFactors C (.up ℤ) 0).app middleCone ≪≫
    h.left.homologyIso ≪≫ HomologicalComplex.homotopyCofiber.XIsoBiprod (diagram.map f) 0 1 rfl ≪≫
    (isoZeroBiprod (isZero_zero C)).symm ≪≫ HomologicalComplex.singleObjXSelf (.up ℤ) 0 Z
/-- The degree-zero E-object of the window 1 ≤ 1 ≤ 2 ≤ 2, with adjacent endpoint degrees −1 and 1. -/

private abbrev W : C := Y.E (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃) (-1) 0 1 rfl rfl
/-- The degree-zero finite-window E-object has its integer chart from EIsoH and the single-complex
interval chart. -/
private def windowIso : W ≅ Z := Y.EIsoH f (-1) 0 1 rfl rfl ≪≫ intervalIso
/-- Endpoint padding for the degree-zero window 1 ≤ 1 ≤ 2 ≤ 2, using the proved degree-1 left and
degree-−1 right vanishings. -/
private abbrev P := Y.finiteIntervalPaddingIso 0 h₀₁ h₁₂ h₂₃ leftEndpoint_isZero rightEndpoint_isZero
/-- The same degree-zero padding isomorphism after exact forgetting to abelian groups, using the images
of those two endpoint zero-object facts. -/
private abbrev PF := (F.mapSpectralObject Y).finiteIntervalPaddingIso 0 h₀₁ h₁₂ h₂₃
  (F.map_isZero leftEndpoint_isZero) (F.map_isZero rightEndpoint_isZero)
/-- The exact forgetful comparison on the degree-zero finite E-window at cuts 1 ≤ 1 ≤ 2 ≤ 2. -/
private abbrev eWindow := F.mapSpectralObjectEIso Y (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃)
  (-1) 0 1 rfl rfl
/-- The exact forgetful comparison on the full-endpoint stable E-object between cuts 1 and 2 in degree
zero. -/
private abbrev eStable := F.mapSpectralObjectEIso Y (stableIntervalLeft (1 : Fin 3))
  (stableIntervalMiddle h₁₂) (stableIntervalRight (2 : Fin 3)) (-1) 0 1 rfl rfl
/-- The mapped degree-zero finite-window chart into the restriction-kernel grade at cuts 1 ≤ 2. -/
private abbrev GF := (F.mapSpectralObject Y).finiteIntervalKernelGradedIso
  0 h₀₁ h₁₂ h₂₃ (F.map_isZero leftEndpoint_isZero) (F.map_isZero rightEndpoint_isZero)
/-- The mapped degree-zero stable-interval chart into the restriction-kernel grade at cuts 1 ≤ 2. -/
private abbrev SF := (F.mapSpectralObject Y).stableIntervalKernelGradedIso 0 h₁₂

example : F.map P.hom ≫ eStable.hom = eWindow.hom ≫ PF.hom :=
  F.mapSpectralObject_finiteIntervalPaddingIso_hom Y 0 h₀₁ h₁₂ h₂₃
    leftEndpoint_isZero rightEndpoint_isZero

example : F.map P.inv ≫ eWindow.hom = eStable.hom ≫ PF.inv :=
  F.mapSpectralObject_finiteIntervalPaddingIso_inv Y 0 h₀₁ h₁₂ h₂₃
    leftEndpoint_isZero rightEndpoint_isZero

example : F.map P.hom ≫ eStable.hom ≫ SF.hom = eWindow.hom ≫ GF.hom :=
  F.mapSpectralObject_finiteIntervalKernelGradedIso Y 0 h₀₁ h₁₂ h₂₃
    leftEndpoint_isZero rightEndpoint_isZero
/-- The integer decoder after exact forgetting of the finite-window object, obtained by mapping its
integer chart. -/

private abbrev readout := (F.mapIso windowIso).hom
/-- The finite-window unit after coefficient forgetting, defined by the inverse integer chart at 1. -/
private def unit : F.obj W := (F.mapIso windowIso).inv (1 : ℤ)
/-- The coefficient image of id + id on the concrete finite-window object. -/
private abbrev action : F.obj W ⟶ F.obj W := F.map (𝟙 W + 𝟙 W)
/-- The constructed finite-window unit has integer readout 1. -/

private theorem unit_readout : readout unit = (1 : ℤ) := by
  have h := congrArg (fun g : F.obj Z ⟶ F.obj Z => g (1 : ℤ)) (F.mapIso windowIso).inv_hom_id
  simpa only [unit, AddCommGrpCat.comp_apply, AddCommGrpCat.id_apply] using h
/-- The coefficient action id + id on the finite-window unit has integer readout 2. -/

private theorem action_readout : readout (action unit) = (2 : ℤ) := by
  rw [F.map_add, F.map_id]
  change readout (unit + unit) = (2 : ℤ)
  rw [map_add, unit_readout]
  rfl

example : action unit ≠ unit := by
  intro h
  have hc := congrArg readout h
  rw [action_readout, unit_readout] at hc
  exact (by decide : (2 : ℤ) ≠ 1) hc
/-- The integer decoder of the mapped restriction-kernel grade, formed from the inverse finite-window
chart, inverse E-object comparison and window decoder. -/

private abbrev gradeReadout := GF.inv ≫ eWindow.inv ≫ readout
/-- For the concrete window, padding and the stable mapped kernel-grade chart followed by the grade
decoder equal the integer window decoder. -/

private theorem grade_readout :
    F.map P.hom ≫ eStable.hom ≫ SF.hom ≫ gradeReadout = readout := by
  rw [F.mapSpectralObject_finiteIntervalKernelGradedIso_assoc Y 0 h₀₁ h₁₂ h₂₃
    leftEndpoint_isZero rightEndpoint_isZero]
  simp only [gradeReadout, Category.assoc, Iso.hom_inv_id_assoc]

example : gradeReadout ((F.map P.hom ≫ eStable.hom ≫ SF.hom) (action unit)) = (2 : ℤ) := by
  have h := congrArg (fun g => g (action unit)) grade_readout
  simpa only [AddCommGrpCat.comp_apply] using h.trans action_readout
/-- The image of the integer window unit in the mapped degree-zero restriction-kernel grade at cuts 1 ≤
2. -/

private abbrev gradePoint := (F.map P.hom ≫ eStable.hom ≫ SF.hom) unit
/-- For n : ℕ, the coefficient transformation n • id of the exact integer-module forgetful functor. -/
private abbrev coefficient (n : ℕ) : F ⟶ F := n • 𝟙 F
/-- The map of the mapped degree-zero restriction-kernel grade at cuts 1 ≤ 2 induced by a coefficient
transformation γ : F → F. -/
private abbrev gradeOf (γ : F ⟶ F) :=
  ((γ.coefficientChangeSpectralObject (Fin 3)).app Y).stableIntervalKernelGradedMap 0 h₁₂
/-- The mapped degree-zero grade action induced by the coefficient transformation n • id_F. -/
private abbrev gradeScalar (n : ℕ) := gradeOf (coefficient n)
/-- The canonical comparison between F of the source kernel grade and the mapped spectral object's
grade, in degree zero at cuts 1 ≤ 2. -/
private abbrev kernelGradeIso := F.mapSpectralObjectKernelGradedIso Y 0 h₁₂
/-- The constructed mapped restriction-kernel grade point has integer readout 1. -/

private theorem gradePoint_readout : gradeReadout gradePoint = (1 : ℤ) := by
  have h := ConcreteCategory.congr_hom grade_readout unit
  simpa only [gradePoint, AddCommGrpCat.comp_apply, unit_readout] using h
/-- For every natural number n, the coefficient transformation n • id_F induces n • id on the mapped
degree-zero restriction-kernel grade. -/

private theorem gradeScalar_eq (n : ℕ) : gradeScalar n = n • 𝟙 _ := by
  have h := (coefficient n).mapSpectralObjectKernelGradedIso_naturality Y 0 h₁₂
  simp only [coefficient, NatTrans.app_nsmul, NatTrans.id_app] at h
  apply (cancel_epi kernelGradeIso.hom).1
  calc
    kernelGradeIso.hom ≫ gradeScalar n = (n • 𝟙 _) ≫ kernelGradeIso.hom := h.symm
    _ = kernelGradeIso.hom ≫ (n • 𝟙 _) := by
      simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]
/-- The scalar grade action n on the constructed point has integer readout n. -/

private theorem gradeScalar_readout (n : ℕ) :
    gradeReadout (gradeScalar n gradePoint) = (n : ℤ) := by
  rw [gradeScalar_eq]
  change gradeReadout (n • gradePoint) = (n : ℤ)
  rw [map_nsmul, gradePoint_readout]
  simp
/-- For natural numbers n and m, composing the coefficient endomorphisms n • id_F and m • id_F gives
(n*m) • id_F. -/

private theorem coefficient_comp (n m : ℕ) : coefficient n ≫ coefficient m = coefficient (n * m) := by
  simp only [coefficient, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
    Category.id_comp, Category.comp_id, nsmul_nsmul]

example : gradeReadout
    ((CategoryTheory.Abelian.SpectralObject.kernelGradedFunctor AddCommGrpCat (Fin 3) 0 h₁₂).map
      (((coefficient 2).coefficientChangeSpectralObject (Fin 3)).app Y) gradePoint) = (2 : ℤ) :=
  gradeScalar_readout 2

example : gradeReadout (gradeScalar 3 gradePoint) = (3 : ℤ) := gradeScalar_readout 3

example : gradeReadout (gradeOf (coefficient 2 ≫ coefficient 3) gradePoint) = (6 : ℤ) := by
  rw [coefficient_comp]
  exact gradeScalar_readout 6

example : gradeScalar 2 gradePoint ≠ gradePoint := by
  intro h
  have hc := congrArg gradeReadout h
  rw [gradeScalar_readout, gradePoint_readout] at hc
  exact (by decide : (2 : ℤ) ≠ 1) hc

example : gradeReadout
    ((CategoryTheory.Abelian.SpectralObject.kernelGradedFunctor AddCommGrpCat (Fin 3) 0 h₁₂).map
      (((coefficient 2).coefficientChangeSpectralObject (Fin 3)).app Y ≫
        ((coefficient 3).coefficientChangeSpectralObject (Fin 3)).app Y) gradePoint) = (6 : ℤ) := by
  rw [Functor.map_comp]
  change gradeReadout (gradeScalar 3 (gradeScalar 2 gradePoint)) = (6 : ℤ)
  rw [gradeScalar_eq, gradeScalar_eq]
  change gradeReadout ((3 : ℕ) • ((2 : ℕ) • gradePoint)) = (6 : ℤ)
  rw [map_nsmul, map_nsmul, gradePoint_readout]
  rfl

example : ((𝟭 C).mapSpectralObjectKernelGradedIso Y 0 h₁₂).hom ≫
    ((Functor.coefficientChangeSpectralObjectIdIso C (Fin 3)).app Y).hom.stableIntervalKernelGradedMap
      0 h₁₂ = 𝟙 (Y.stableIntervalKernelGraded 0 h₁₂) :=
  Functor.mapSpectralObjectKernelGradedIso_id Y 0 h₁₂
/-- The exact universe-lift functor from abelian groups in universe zero to abelian groups in universe
one. -/

private abbrev L : AddCommGrpCat.{0} ⥤ AddCommGrpCat.{1} := AddCommGrpCat.uliftFunctor.{1, 0}

example : ((F ⋙ L).mapSpectralObjectKernelGradedIso Y 0 h₁₂).hom ≫
    ((F.coefficientChangeSpectralObjectCompIso L (Fin 3)).app Y).hom.stableIntervalKernelGradedMap 0 h₁₂ =
      L.map kernelGradeIso.hom ≫ (L.mapSpectralObjectKernelGradedIso (F.mapSpectralObject Y) 0 h₁₂).hom :=
  F.mapSpectralObjectKernelGradedIso_comp L Y 0 h₁₂

end EndpointStabilizationIntegerCoefficient
