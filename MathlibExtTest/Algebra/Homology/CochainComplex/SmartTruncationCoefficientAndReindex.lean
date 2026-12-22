/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExtTest.Algebra.Homology.CochainComplex.SmartTruncationUnboundedPeriodic
import MathlibExtTest.Algebra.Homology.CochainComplex.SmartTruncationIntervalConeSigns

/-!
# Coefficient and reindexed-cut callers of the unbounded smart homotopy API

The coefficient functor forgets rational scalar multiplication and retains
the actual underlying additive groups and homotopy components. Multiplication
by two gives a nonidentity coefficient natural transformation. Its value on
the retained odd-degree contraction is two, while the contraction itself is one.

The integer-cut indexing functor translates every cut by two. Its input is
still the unbounded periodic complex; no bounded model or replacement
comparison isomorphism is supplied.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open SmartTruncationUnboundedPeriodic

namespace SmartTruncationCoefficientAndReindex

local notation "Q" => ModuleCat.of ℚ ℚ

def coefficients : ModuleCat ℚ ⥤ AddCommGrpCat := forget₂ _ _

instance : coefficients.Additive := by
  change (forget₂ (ModuleCat ℚ) AddCommGrpCat).Additive
  infer_instance

def doubleCoefficient : coefficients ⟶ coefficients where
  app X := (2 : ℤ) • 𝟙 (coefficients.obj X)
  naturality f := by simp

theorem mapped_contraction_coordinate :
    coefficients.map (upperChart 2 1 (by omega)).inv ≫
        (CochainComplex.mapSmartTruncLEHomotopy coefficients contraction 2).hom 1 0 ≫
        coefficients.map (upperChart 2 0 (by omega)).hom = 𝟙 (coefficients.obj Q) := by
  rw [CochainComplex.mapSmartTruncLEHomotopy_hom,
    ← Functor.map_comp, ← Functor.map_comp, upper_hom_coordinate 2 (by omega),
    Functor.map_id]

theorem mapped_contraction_nonzero :
    coefficients.map (upperChart 2 1 (by omega)).inv ≫
        (CochainComplex.mapSmartTruncLEHomotopy coefficients contraction 2).hom 1 0 ≫
        coefficients.map (upperChart 2 0 (by omega)).hom ≠ 0 := by
  rw [mapped_contraction_coordinate]
  intro hh
  have hvalue := congrArg
    (fun f : coefficients.obj Q ⟶ coefficients.obj Q => f.hom (1 : ℚ)) hh
  norm_num at hvalue

theorem coefficient_two_not_identity : doubleCoefficient.app Q ≠ 𝟙 (coefficients.obj Q) := by
  intro hh
  have hvalue := congrArg
    (fun f : coefficients.obj Q ⟶ coefficients.obj Q => f.hom (1 : ℚ)) hh
  norm_num [doubleCoefficient] at hvalue

def translatedCuts : ℤ ⥤ ℤ where
  obj n := n + 2
  map f := homOfLE (by have hf := leOfHom f; omega)

def translatedContraction :
    HomologicalComplex.NaturalDiagramHomotopy
      (whiskerLeft translatedCuts (CochainComplex.smartTruncLEFiltrationMap (𝟙 periodic)))
      (whiskerLeft translatedCuts
        (CochainComplex.smartTruncLEFiltrationMap (0 : periodic ⟶ periodic))) :=
  CochainComplex.smartTruncLEFiltrationNaturalHomotopy_reindex translatedCuts contraction

theorem translated_zero_cut_component :
    (translatedContraction.app 0).hom 1 0 = (contraction.smartTruncLE 2).hom 1 0 := rfl

example :
    coefficients.map (upperChart 2 1 (by omega)).inv ≫
        (CochainComplex.mapSmartTruncLEHomotopy coefficients contraction 2).hom 1 0 ≫
        coefficients.map (upperChart 2 0 (by omega)).hom = 𝟙 (coefficients.obj Q) :=
  mapped_contraction_coordinate

example :
    coefficients.map (upperChart 2 1 (by omega)).inv ≫
        (CochainComplex.mapSmartTruncLEHomotopy coefficients contraction 2).hom 1 0 ≫
        coefficients.map (upperChart 2 0 (by omega)).hom ≠ 0 :=
  mapped_contraction_nonzero

example : doubleCoefficient.app Q ≠ 𝟙 (coefficients.obj Q) := coefficient_two_not_identity

example :
    doubleCoefficient.app ((periodic.truncLE 2).X 1) ≫
        (CochainComplex.mapSmartTruncLEHomotopy coefficients contraction 2).hom 1 0 =
      (CochainComplex.mapSmartTruncLEHomotopy coefficients contraction 2).hom 1 0 ≫
        doubleCoefficient.app ((periodic.truncLE 2).X 0) :=
  CochainComplex.mapSmartTruncLEHomotopy_coefficient_naturality doubleCoefficient contraction 2 1 0

example (n : ℤ) :
    homologyMap ((coefficients.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (CochainComplex.truncLEMap (𝟙 periodic) 2)) n =
        homologyMap ((coefficients.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (CochainComplex.truncLEMap (0 : periodic ⟶ periodic) 2)) n :=
  CochainComplex.homologyMap_map_smartTruncLE_eq coefficients contraction 2 n

example :
    (upperChart 2 1 (by omega)).inv ≫ (translatedContraction.app 0).hom 1 0 ≫
        (upperChart 2 0 (by omega)).hom = 𝟙 Q := by
  rw [translated_zero_cut_component]
  exact upper_hom_coordinate 2 (by omega)

example : coefficients.map (-(𝟙 Q)) = -(𝟙 (coefficients.obj Q)) := by
  rw [Functor.map_neg, Functor.map_id]

example :
    coefficients.map
        ((upperChart 2 0 (by omega)).inv ≫
          (CochainComplex.mappingCone.inl SmartTruncationIntervalConeSigns.transition).v
            0 (-1) (by omega) ≫
          SmartTruncationIntervalConeSigns.relative.d (-1) 0 ≫
          (CochainComplex.mappingCone.fst SmartTruncationIntervalConeSigns.transition).1.v
            0 1 rfl ≫ (upperChart 2 1 (by omega)).hom) =
      -(𝟙 (coefficients.obj Q)) := by
  rw [SmartTruncationIntervalConeSigns.cone_d_lower_coordinate,
    Functor.map_neg, Functor.map_id]

example :
    coefficients.map
        ((upperChart 2 0 (by omega)).inv ≫
          (CochainComplex.mappingCone.inl SmartTruncationIntervalConeSigns.transition).v
            0 (-1) (by omega) ≫
          SmartTruncationIntervalConeSigns.relative.d (-1) 0 ≫
          (CochainComplex.mappingCone.snd SmartTruncationIntervalConeSigns.transition).v
            0 0 (add_zero 0) ≫ (upperChart 4 0 (by omega)).hom) =
      𝟙 (coefficients.obj Q) := by
  rw [SmartTruncationIntervalConeSigns.cone_d_upper_coordinate, Functor.map_id]

example :
    (coefficients.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (CochainComplex.mappingCone.inr
          (periodic.smartTruncLETransition SmartTruncationIntervalConeSigns.cutRelation)) ≫
        (CochainComplex.smartTruncLEIntervalConeCoefficientIso coefficients periodic
          SmartTruncationIntervalConeSigns.cutRelation).hom =
      CochainComplex.mappingCone.inr
        ((coefficients.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (periodic.smartTruncLETransition SmartTruncationIntervalConeSigns.cutRelation)) :=
  CochainComplex.smartTruncLEIntervalConeCoefficientIso_inr coefficients periodic
    SmartTruncationIntervalConeSigns.cutRelation

example (n : ℤ) :
    ((coefficients.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (CochainComplex.smartTruncLEIntervalCone periodic
        SmartTruncationIntervalConeSigns.cutRelation)).homology n ≅
        (CochainComplex.mappingCone
          ((coefficients.mapHomologicalComplex (ComplexShape.up ℤ)).map
            (periodic.smartTruncLETransition
              SmartTruncationIntervalConeSigns.cutRelation))).homology n :=
  CochainComplex.smartTruncLEIntervalConeCoefficientHomologyIso coefficients periodic
    SmartTruncationIntervalConeSigns.cutRelation n

end SmartTruncationCoefficientAndReindex
