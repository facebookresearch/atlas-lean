/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.CochainComplex.SmartTruncationIntervalCone
import MathlibExtTest.Algebra.Homology.CochainComplex.SmartTruncationUnboundedPeriodic

/-!
# Nonzero signed interval-cone clients for an unbounded smart filtration

Use the independently defined periodic rational cochain complex. The interval
`2 → 4` is proper and both stages are nonzero. Its native cone differential
from degree `-1` to degree `0`, applied to the lower summand, has coordinates
`(-1, +1)` through the actual stage charts. The first coordinate is the
negative source differential; the second is the new transition map.

The cases also use the public interval-cone functor and the public natural
diagram homotopy of the whole integer-cut filtration. No cone outcome
isomorphism or zero-filtration hypothesis is supplied.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open SmartTruncationUnboundedPeriodic
open scoped ZeroObject

namespace SmartTruncationIntervalConeSigns

local notation "Q" => ModuleCat.of ℚ ℚ
local notation "A" => periodic.truncLE 2
local notation "B" => periodic.truncLE 4

def cutRelation : (2 : ℤ) ≤ 4 := by omega

def transition : A ⟶ B := periodic.smartTruncLETransition cutRelation

def relative : CochainComplex (ModuleCat ℚ) ℤ :=
  CochainComplex.smartTruncLEIntervalCone periodic cutRelation

theorem relative_native : relative = CochainComplex.mappingCone transition := rfl

theorem source_d_coordinate :
    (upperChart 2 0 (by omega)).inv ≫ A.d 0 1 ≫
        (upperChart 2 1 (by omega)).hom = 𝟙 Q := by
  rw [upperChart_hom, ← (periodic.ιTruncLE 2).comm 0 1]
  change (upperChart 2 0 (by omega)).inv ≫
    (upperChart 2 0 (by omega)).hom ≫ periodic.d 0 1 = 𝟙 Q
  rw [Iso.inv_hom_id_assoc, periodic_d_next]
  norm_num [differential]

theorem transition_zero_coordinate :
    (upperChart 2 0 (by omega)).inv ≫ transition.f 0 ≫
        (upperChart 4 0 (by omega)).hom = 𝟙 Q :=
  transition_coordinate cutRelation 0 (by omega)

/-- The actual lower-summand component of the native interval-cone differential. -/
theorem cone_d_lower_coordinate :
    (upperChart 2 0 (by omega)).inv ≫
        (CochainComplex.mappingCone.inl transition).v 0 (-1) (by omega) ≫
        relative.d (-1) 0 ≫
        (CochainComplex.mappingCone.fst transition).1.v 0 1 rfl ≫
        (upperChart 2 1 (by omega)).hom = -(𝟙 Q) := by
  rw [CochainComplex.mappingCone.inl_v_d_assoc transition 0 (-1) 1
    (by omega) (by omega)]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
    CochainComplex.mappingCone.inr_f_fst_v, comp_zero, zero_comp,
    CochainComplex.mappingCone.inl_v_fst_v_assoc, zero_sub,
    Preadditive.comp_neg, Preadditive.neg_comp]
  rw [source_d_coordinate]

/-- The actual upper-summand component is the newly constructed transition. -/
theorem cone_d_upper_coordinate :
    (upperChart 2 0 (by omega)).inv ≫
        (CochainComplex.mappingCone.inl transition).v 0 (-1) (by omega) ≫
        relative.d (-1) 0 ≫
        (CochainComplex.mappingCone.snd transition).v 0 0 (add_zero 0) ≫
        (upperChart 4 0 (by omega)).hom = 𝟙 Q := by
  rw [CochainComplex.mappingCone.inl_v_d_assoc transition 0 (-1) 1
    (by omega) (by omega)]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
    CochainComplex.mappingCone.inl_v_snd_v, comp_zero, zero_comp,
    CochainComplex.mappingCone.inr_f_snd_v_assoc, sub_zero]
  rw [transition_zero_coordinate]

theorem negative_coordinate_not_positive : (-(𝟙 Q) : Q ⟶ Q) ≠ 𝟙 Q := by
  intro hh
  have hvalue := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) hh
  norm_num at hvalue

theorem positive_coordinate_nonzero : (𝟙 Q : Q ⟶ Q) ≠ 0 := by
  intro hh
  have hvalue := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) hh
  norm_num at hvalue

theorem relative_X_nonzero : ¬ IsZero (relative.X (-1)) := by
  intro hz
  have hpair := (CochainComplex.mappingCone.isZero_X_iff transition (-1)).1 hz
  exact upper_stage_nonzero 2 0 (by omega) (by simpa using hpair.1)

theorem relative_id_nonzero : (𝟙 relative : relative ⟶ relative) ≠ 0 := by
  intro hh
  have hz : IsZero relative := (IsZero.iff_id_eq_zero _).2 hh
  exact relative_X_nonzero
    ((HomologicalComplex.eval (ModuleCat ℚ) (ComplexShape.up ℤ) (-1)).map_isZero hz)

theorem public_interval_map_id_nonzero :
    CochainComplex.smartTruncLEIntervalConeMap (𝟙 periodic) cutRelation ≠ 0 := by
  rw [CochainComplex.smartTruncLEIntervalConeMap_id]
  exact relative_id_nonzero

theorem native_interval_functor_nonzero_object :
    ¬ IsZero (((CochainComplex.smartTruncLEIntervalConeFunctor cutRelation).obj periodic).X
      (-1)) := relative_X_nonzero

example : ¬ IsZero (A.X 0) := upper_stage_nonzero 2 0 (by omega)

example : ¬ IsZero (B.X 3) := upper_stage_nonzero 4 3 (by omega)

example : ¬ IsIso transition := transition_two_four_not_isIso

example :
    (upperChart 2 0 (by omega)).inv ≫
        (CochainComplex.mappingCone.inl transition).v 0 (-1) (by omega) ≫
        relative.d (-1) 0 ≫
        (CochainComplex.mappingCone.fst transition).1.v 0 1 rfl ≫
        (upperChart 2 1 (by omega)).hom = -(𝟙 Q) :=
  cone_d_lower_coordinate

example :
    (upperChart 2 0 (by omega)).inv ≫
        (CochainComplex.mappingCone.inl transition).v 0 (-1) (by omega) ≫
        relative.d (-1) 0 ≫
        (CochainComplex.mappingCone.snd transition).v 0 0 (add_zero 0) ≫
        (upperChart 4 0 (by omega)).hom = 𝟙 Q :=
  cone_d_upper_coordinate

example : (-(𝟙 Q) : Q ⟶ Q) ≠ 𝟙 Q := negative_coordinate_not_positive

example : (𝟙 Q : Q ⟶ Q) ≠ 0 := positive_coordinate_nonzero

example : ¬ IsZero (relative.X (-1)) := relative_X_nonzero

example :
    CochainComplex.smartTruncLEIntervalConeMap (𝟙 periodic) cutRelation ≠ 0 :=
  public_interval_map_id_nonzero

example :
    ((CochainComplex.smartTruncLEIntervalConeFunctor cutRelation).map (𝟙 periodic)) =
      𝟙 relative :=
  CochainComplex.smartTruncLEIntervalConeMap_id periodic cutRelation

example :
    ((CochainComplex.smartTruncLEFiltrationNaturalHomotopy contraction).app 2).hom 1 0 ≫
        transition.f 0 =
      transition.f 1 ≫
        ((CochainComplex.smartTruncLEFiltrationNaturalHomotopy contraction).app 4).hom 1 0 :=
  (CochainComplex.smartTruncLETransition_homotopy_naturality contraction cutRelation 1 0).symm

example :
    (upperChart 2 1 (by omega)).inv ≫
        transition.f 1 ≫ (contraction.smartTruncLE 4).hom 1 0 ≫
        (upperChart 4 0 (by omega)).hom = 𝟙 Q := by
  rw [upperChart_hom, CochainComplex.smartTruncLE_transition_hom_iota]
  change (upperChart 2 1 (by omega)).inv ≫
    (upperChart 2 1 (by omega)).hom ≫ reverseHom 1 0 = 𝟙 Q
  rw [Iso.inv_hom_id_assoc]
  norm_num [reverseHom]

example :
    (upperChart 2 1 (by omega)).inv ≫
        (contraction.smartTruncLE 2).hom 1 0 ≫ transition.f 0 ≫
        (upperChart 4 0 (by omega)).hom = 𝟙 Q := by
  rw [upperChart_hom, CochainComplex.smartTruncLETransition_f_iota]
  exact upper_hom_coordinate 2 (by omega)

end SmartTruncationIntervalConeSigns
