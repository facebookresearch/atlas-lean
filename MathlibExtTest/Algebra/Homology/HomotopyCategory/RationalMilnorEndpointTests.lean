/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainRoosEpiMilnor
public import MathlibExtTest.Algebra.Homology.HomotopyCategory.RationalKInjectiveLimitTests
public import Mathlib.Algebra.Category.ModuleCat.AB
public meta import Mathlib.Tactic.NormNum

/-!
# The Milnor comparison for the rational halving tower

The multiplication-by-two tower of rational single complexes has zero
stage homology in degree minus one. Its original previous-homology Roos
cokernel is therefore zero. The canonical Milnor sequence makes the
right comparison an isomorphism in degree zero.

The existing nonzero limit class maps to a nonzero endpoint class whose
original projections read one and one half. The inverse of the earned
comparison recovers the same original class.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace RationalKInjectiveLimit.Milnor

/-- The proved graded sections give the actual cochain Roos epimorphism. -/
instance tower_difference_epi : Epi (sequentialDifference tower) :=
  CochainComplex.sequentialDifference_epi_of_degreewise_sections tower
    (fun _ n => (stageMap (1 / 2)).f n) tower_graded_section

/-- The original previous-homology tower. -/
def previousTower : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ :=
  tower ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (.up ℤ) (-1)

/-- The original current-homology tower. -/
def currentTower : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ :=
  tower ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (.up ℤ) 0

/-- Single-complex support gives the negative-degree vanishing. -/
theorem previousStage_isZero (p : ℕ) : IsZero (previousTower.obj (op p)) := by
  change IsZero (stage.homology (-1))
  exact HomologicalComplex.isZero_single_obj_homology
    (.up ℤ) 0 rationalModule (-1) (by decide)

/-- The product of the actual previous-homology stage objects is zero. -/
theorem previousProduct_isZero : IsZero (sequentialProduct previousTower) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply Pi.hom_ext
  intro p
  simpa only [Category.id_comp, zero_comp] using
    (previousStage_isZero p).eq_zero_of_tgt
      (Pi.π (fun p : ℕ => previousTower.obj (op p)) p)

/-- The original cokernel projection from the zero product makes lim¹ zero. -/
theorem previousLimOne_isZero : IsZero (sequentialLimOne previousTower) := by
  letI : Epi (sequentialLimOneπ previousTower) := by
    change Epi (cokernel.π (sequentialDifference previousTower))
    infer_instance
  apply (IsZero.iff_id_eq_zero _).2
  apply (cancel_epi (sequentialLimOneπ previousTower)).1
  rw [Category.comp_id, comp_zero]
  exact previousProduct_isZero.eq_zero_of_src _

/-- The genuine left Milnor map vanishes because its actual source is zero. -/
theorem leftMap_zero : CochainRoosEpiMilnor.leftMap tower 0 = 0 :=
  previousLimOne_isZero.eq_zero_of_src _

/-- The connecting morphism of the Roos short exact sequence vanishes in degree zero. -/
theorem roosConnecting_zero :
    (CochainRoosEpiMilnor.roosShortExact tower).δ (-1) 0
      (by change (-1 : ℤ) + 1 = 0; norm_num) = 0 := by
  apply (cancel_epi (CochainSequentialMilnorHomology.productHomologyIso tower (-1)).inv).1
  have h := CochainRoosEpiMilnor.leftMap_connecting tower 0
  rw [leftMap_zero, comp_zero] at h
  simpa only [comp_zero] using h.symm

/-- The short exact Milnor sequence and the proved zero left term earn the right isomorphism. -/
theorem rightMap_isIso : IsIso (CochainRoosEpiMilnor.rightMap tower 0) :=
  ((CochainRoosEpiMilnor.sequence_shortExact tower 0).isIso_g_iff).2 previousLimOne_isZero

/-- The isomorphism is the original canonical right Milnor map. -/
def rightIso : (limit tower).homology 0 ≅ limit currentTower := by
  letI := rightMap_isIso
  exact asIso (CochainRoosEpiMilnor.rightMap tower 0)

/-- The endpoint class is the forward image of the original nonzero class. -/
def endpointClass : limit currentTower :=
  (CochainRoosEpiMilnor.rightMap tower 0).hom unitLimitClass

/-- The endpoint reader uses the original homology-tower projection. -/
def endpointProjection (p : ℕ) : limit currentTower ⟶ rationalModule :=
  limit.π currentTower (op p) ≫ stageHomologyIso.hom

/-- The canonical comparison preserves every original projection reader. -/
theorem rightMap_endpointProjection (p : ℕ) :
    CochainRoosEpiMilnor.rightMap tower 0 ≫ endpointProjection p = readout p := by
  simpa only [endpointProjection, readout, Category.assoc] using
    congrArg (fun f => f ≫ stageHomologyIso.hom)
      (CochainRoosEpiMilnor.rightMap_projection tower 0 p)

/-- The actual endpoint class has the same rational compatible coordinates. -/
theorem endpointClass_readout (p : ℕ) :
    (endpointProjection p).hom endpointClass = coordinate p := by
  change (CochainRoosEpiMilnor.rightMap tower 0 ≫ endpointProjection p).hom
    unitLimitClass = coordinate p
  rw [rightMap_endpointProjection]
  exact readout_unitLimitClass p

theorem endpointClass_ne_zero : endpointClass ≠ 0 := by
  intro h
  have hx := endpointClass_readout 0
  rw [h, map_zero] at hx
  norm_num [coordinate] at hx

/-- The inverse of the comparison recovers the original class. -/
theorem rightIso_inv_endpointClass : rightIso.inv.hom endpointClass = unitLimitClass := by
  change (rightIso.hom ≫ rightIso.inv).hom unitLimitClass =
    (𝟙 ((limit tower).homology 0)).hom unitLimitClass
  exact congrArg
    (fun f : (limit tower).homology 0 ⟶ (limit tower).homology 0 => f.hom unitLimitClass)
    rightIso.hom_inv_id

example : (endpointProjection 0).hom endpointClass = 1 := by
  simpa [coordinate] using endpointClass_readout 0

example : (endpointProjection 1).hom endpointClass = (1 / 2 : ℚ) := by
  simpa [coordinate] using endpointClass_readout 1

/-- The same endpoint class retains the integer coefficient-two control. -/
theorem endpointProjection_twice (p : ℕ) :
    (endpointProjection p).hom ((2 : ℤ) • endpointClass) = 2 * coordinate p := by
  rw [map_smul, endpointClass_readout, zsmul_eq_mul]

theorem twiceEndpointClass_ne_endpointClass : (2 : ℤ) • endpointClass ≠ endpointClass := by
  intro h
  have hx := endpointProjection_twice 0
  rw [h, endpointClass_readout] at hx
  norm_num [coordinate] at hx

end RationalKInjectiveLimit.Milnor
