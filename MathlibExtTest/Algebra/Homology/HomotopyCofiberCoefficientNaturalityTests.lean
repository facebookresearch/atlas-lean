/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

import MathlibExt.Algebra.Homology.HomotopyCofiberCoefficientNaturality
import Mathlib.Algebra.Category.ModuleCat.Abelian
meta import Mathlib.Tactic.NormNum

/-!
# A noninvertible coefficient map on a rational cofiber

The arrow is twice the identity of the rational singleton in degree zero.
The coefficient functor doubles each module. Its first-coordinate projection
fixes one actual shifted source coordinate of the mapped cofiber and kills
the other in degree minus one. The surviving coordinate and the kernel
coordinate both have rational readout one. Thus the cofiber map has a
nonzero kernel, while the native coefficient comparison remains natural.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomotopyCofiberCoefficientNaturalityTests

noncomputable section

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q : C := ModuleCat.of ℚ ℚ
private abbrev c := ComplexShape.up ℤ
private abbrev point : CochainComplex C ℤ := (HomologicalComplex.single C c 0).obj Q
private abbrev φ : point ⟶ point := (2 : ℤ) • 𝟙 point
private abbrev pointZeroIso : point.X 0 ≅ Q := HomologicalComplex.singleObjXSelf c 0 Q

private def doubling : C ⥤ C where
  obj X := X ⊞ X
  map f := biprod.map f f
  map_id X := by
    apply biprod.hom_ext <;> simp
  map_comp f g := by
    apply biprod.hom_ext <;> simp [Category.assoc]

private instance doubling_additive : doubling.Additive where
  map_add {X Y f g} := by
    change biprod.map (f + g) (f + g) =
      (biprod.map f f : X ⊞ X ⟶ Y ⊞ Y) + biprod.map g g
    apply biprod.hom_ext
    · simp only [biprod.map_fst, Preadditive.add_comp, Preadditive.comp_add]
    · simp only [biprod.map_snd, Preadditive.add_comp, Preadditive.comp_add]

private def coefficientProjection : doubling ⟶ doubling where
  app X := (biprod.fst : X ⊞ X ⟶ X) ≫ (biprod.inl : X ⟶ X ⊞ X)
  naturality {X Y} f := by
    dsimp [doubling]
    simp [Category.assoc]

private lemma predecessor (j : ℤ) : ∃ i, c.Rel i j := by
  refine ⟨j - 1, ?_⟩
  change j - 1 + 1 = j
  exact sub_add_cancel j 1

private lemma edge : c.Rel (-1) 0 := by
  change (-1 : ℤ) + 1 = 0
  norm_num

private abbrev mappedArrow : CochainComplex C ℤ := (doubling.mapHomologicalComplex c).obj point
private abbrev mappedφ : mappedArrow ⟶ mappedArrow := (doubling.mapHomologicalComplex c).map φ
private abbrev cone := homotopyCofiber mappedφ

private def coefficientArrow : Arrow.mk mappedφ ⟶ Arrow.mk mappedφ :=
  ((Functor.mapArrowFunctor _ _).map
    (coefficientProjection.mapHomologicalComplex c)).app (Arrow.mk φ)

private def coefficientCofiberMap : cone ⟶ cone :=
  homotopyCofiber.mapArrowHom mappedφ mappedφ predecessor coefficientArrow

private def leftUnit : Q ⟶ cone.X (-1) :=
  pointZeroIso.inv ≫ (biprod.inl : point.X 0 ⟶ point.X 0 ⊞ point.X 0) ≫
    homotopyCofiber.inlX mappedφ 0 (-1) edge

private def rightUnit : Q ⟶ cone.X (-1) :=
  pointZeroIso.inv ≫ (biprod.inr : point.X 0 ⟶ point.X 0 ⊞ point.X 0) ≫
    homotopyCofiber.inlX mappedφ 0 (-1) edge

private def leftReader : cone.X (-1) ⟶ Q :=
  homotopyCofiber.fstX mappedφ (-1) 0 edge ≫
    (biprod.fst : point.X 0 ⊞ point.X 0 ⟶ point.X 0) ≫ pointZeroIso.hom

private def rightReader : cone.X (-1) ⟶ Q :=
  homotopyCofiber.fstX mappedφ (-1) 0 edge ≫
    (biprod.snd : point.X 0 ⊞ point.X 0 ⟶ point.X 0) ≫ pointZeroIso.hom

private lemma leftUnit_reader : leftUnit ≫ leftReader = 𝟙 Q := by
  dsimp only [leftUnit, leftReader]
  erw [Category.assoc, Category.assoc,
    homotopyCofiber.inlX_fstX_assoc mappedφ 0 (-1) edge,
    biprod.inl_fst_assoc (X := point.X 0) (Y := point.X 0),
    Category.id_comp, Iso.inv_hom_id]

private lemma rightUnit_reader : rightUnit ≫ rightReader = 𝟙 Q := by
  dsimp only [rightUnit, rightReader]
  erw [Category.assoc, Category.assoc,
    homotopyCofiber.inlX_fstX_assoc mappedφ 0 (-1) edge,
    biprod.inr_snd_assoc (X := point.X 0) (Y := point.X 0),
    Category.id_comp, Iso.inv_hom_id]

private lemma leftUnit_map : leftUnit ≫ coefficientCofiberMap.f (-1) = leftUnit := by
  change pointZeroIso.inv ≫ (biprod.inl : point.X 0 ⟶ point.X 0 ⊞ point.X 0) ≫
      homotopyCofiber.inlX mappedφ 0 (-1) edge ≫
        (homotopyCofiber.mapArrowHom mappedφ mappedφ predecessor coefficientArrow).f (-1) =
    pointZeroIso.inv ≫ (biprod.inl : point.X 0 ⟶ point.X 0 ⊞ point.X 0) ≫
      homotopyCofiber.inlX mappedφ 0 (-1) edge
  erw [homotopyCofiber.inlX_mapArrowHom predecessor coefficientArrow 0 (-1) edge]
  change pointZeroIso.inv ≫ (biprod.inl : point.X 0 ⟶ point.X 0 ⊞ point.X 0) ≫
      (biprod.fst : point.X 0 ⊞ point.X 0 ⟶ point.X 0) ≫
        (biprod.inl : point.X 0 ⟶ point.X 0 ⊞ point.X 0) ≫
          homotopyCofiber.inlX mappedφ 0 (-1) edge =
    pointZeroIso.inv ≫ (biprod.inl : point.X 0 ⟶ point.X 0 ⊞ point.X 0) ≫
      homotopyCofiber.inlX mappedφ 0 (-1) edge
  simp only [biprod.inl_fst_assoc (X := point.X 0) (Y := point.X 0), Category.id_comp]

private lemma rightUnit_map : rightUnit ≫ coefficientCofiberMap.f (-1) = 0 := by
  change pointZeroIso.inv ≫ (biprod.inr : point.X 0 ⟶ point.X 0 ⊞ point.X 0) ≫
      homotopyCofiber.inlX mappedφ 0 (-1) edge ≫
        (homotopyCofiber.mapArrowHom mappedφ mappedφ predecessor coefficientArrow).f (-1) = 0
  erw [homotopyCofiber.inlX_mapArrowHom predecessor coefficientArrow 0 (-1) edge]
  change pointZeroIso.inv ≫ (biprod.inr : point.X 0 ⟶ point.X 0 ⊞ point.X 0) ≫
      (biprod.fst : point.X 0 ⊞ point.X 0 ⟶ point.X 0) ≫
        (biprod.inl : point.X 0 ⟶ point.X 0 ⊞ point.X 0) ≫
          homotopyCofiber.inlX mappedφ 0 (-1) edge = 0
  simp only [biprod.inr_fst_assoc (X := point.X 0) (Y := point.X 0), zero_comp, comp_zero]

private lemma rightUnit_nonzero : rightUnit ≠ 0 := by
  intro h
  have hv := rightUnit_reader
  rw [h, zero_comp] at hv
  have h1 := ConcreteCategory.congr_hom hv (1 : ℚ)
  change (0 : ℚ) = 1 at h1
  norm_num at h1

private lemma coefficientCofiberMap_not_iso : ¬ IsIso coefficientCofiberMap := by
  intro h
  letI := h
  letI : IsIso (coefficientCofiberMap.f (-1)) := by
    change IsIso ((HomologicalComplex.eval C c (-1)).map coefficientCofiberMap)
    infer_instance
  have hz : rightUnit = 0 := (cancel_mono (coefficientCofiberMap.f (-1))).1 (by
    rw [rightUnit_map, zero_comp])
  exact rightUnit_nonzero hz

example :
    (coefficientProjection.mapHomologicalComplex c).app (homotopyCofiber φ) ≫
        (homotopyCofiber.mapHomologicalComplexObjIso φ doubling).hom =
      (homotopyCofiber.mapHomologicalComplexObjIso φ doubling).hom ≫ coefficientCofiberMap ∧
    (leftUnit ≫ leftReader).hom (1 : ℚ) = 1 ∧
    (rightUnit ≫ rightReader).hom (1 : ℚ) = 1 ∧
    leftUnit ≫ coefficientCofiberMap.f (-1) = leftUnit ∧
    rightUnit ≫ coefficientCofiberMap.f (-1) = 0 ∧
    rightUnit ≠ 0 ∧ ¬ IsIso coefficientCofiberMap := by
  refine ⟨homotopyCofiber.mapHomologicalComplexObjIso_coefficient_naturality
    φ doubling doubling coefficientProjection predecessor, ?_, ?_, leftUnit_map,
    rightUnit_map, rightUnit_nonzero, coefficientCofiberMap_not_iso⟩
  · rw [leftUnit_reader]
    rfl
  · rw [rightUnit_reader]
    rfl

#print axioms HomologicalComplex.homotopyCofiber.mapped_ext_from_X
#print axioms HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjIso_naturality
#print axioms HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjIso_coefficient_naturality
#print axioms HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjIso_comp

end

end HomotopyCofiberCoefficientNaturalityTests
