/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.RingTheory.Flat.TorsionFree
public import MathlibExt.Algebra.Homology.IntegerVerticalSignTwistTarget
public meta import Mathlib.Tactic.NormNum

/-!
# Nonflat coefficients and the negative integer untwisting phase

The native single integer cochain complex places ℤ/3 in degree -1. Its
homology coordinate is the original coefficient module. The identity chart
of the signed complex retains class 1, while the canonical untwisting phase
reads it as 2 for horizontal degree -1 and as 1 for horizontal degree 2.

The exact integer-module forgetful target carries the same original class
through the preserved-homology comparison. Its untwisting reader still
returns 2, distinct from the identity reader and zero. The coefficient module is nonflat.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace MathlibExtTest.IntegerSignExactTargetZModThree

local notation "C" => ModuleCat.{0} ℤ
local notation "E" => AddCommGrpCat.{0}
local notation "H" => (forget₂ C E)
local notation "HC" => H.mapHomologicalComplex (.up ℤ)

/-- The original nonflat integer coefficient module. -/
abbrev coefficient : C := ModuleCat.of ℤ (ZMod 3)

/-- The actual native single cochain complex in negative degree. -/
abbrev K : CochainComplex C ℤ :=
  (HomologicalComplex.single C (.up ℤ) (-1)).obj coefficient

/-- The coefficient module is nonflat because regular integer 3 kills class 1. -/
theorem coefficient_not_flat : ¬ Module.Flat ℤ (ZMod 3) := by
  intro hf
  letI := hf
  have hr : IsSMulRegular (ZMod 3) (3 : ℤ) :=
    Module.Flat.isSMulRegular_of_isRegular (.of_ne_zero (by decide : (3 : ℤ) ≠ 0))
  exact (by decide : (1 : ZMod 3) ≠ 0) (hr (by norm_num))

/-- The native single-complex homology coordinate in degree -1. -/
def coordinate : K.homology (-1) ≅ coefficient :=
  HomologicalComplex.singleObjHomologySelfIso (.up ℤ) (-1) coefficient

/-- The signed single complex has a literal identity-component chart,
earned from its actual zero differentials. -/
def identityChart (q : ℤ) : K.verticalIntegerSignTwist q ≅ K :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (fun i j _ => by
    change (𝟙 _) ≫ K.d i j = (q.negOnePow • K.d i j) ≫ 𝟙 _
    simp only [K, HomologicalComplex.single_obj_d, smul_zero,
      comp_zero, zero_comp])

/-- The signed homology coordinate comes from the identity chart and the
native single-complex homology coordinate. -/
def signedCoordinate (q : ℤ) : (K.verticalIntegerSignTwist q).homology (-1) ≅ coefficient :=
  (HomologicalComplex.homologyFunctor C (.up ℤ) (-1)).mapIso (identityChart q) ≪≫ coordinate

/-- The original class 1 before applying either untwisting or the target functor. -/
def originalClass (q : ℤ) : (K.verticalIntegerSignTwist q).homology (-1) :=
  (signedCoordinate q).inv (1 : ZMod 3)

/-- The identity-component homology chart reads the original class as 1. -/
theorem originalClass_coordinate (q : ℤ) :
    (signedCoordinate q).hom (originalClass q) = 1 :=
  congrArg (fun f : coefficient ⟶ coefficient => f (1 : ZMod 3))
    (signedCoordinate q).inv_hom_id

/-- The original class is nonzero for every horizontal integer degree. -/
theorem originalClass_ne_zero (q : ℤ) : originalClass q ≠ 0 := by
  intro hz
  have hr := originalClass_coordinate q
  rw [hz, map_zero] at hr
  exact (by decide : (1 : ZMod 3) ≠ 0) hr.symm

/-- The canonical cochain untwisting map is the identity chart followed by
the actual integer phase on the original single coefficient module. -/
theorem phase_single_map (q : ℤ) :
    (identityChart q).hom ≫ (HomologicalComplex.single C (.up ℤ) (-1)).map
        (((-1 : ℤ) * q).negOnePow • 𝟙 coefficient) =
      (K.verticalIntegerSignTwistIso q).hom := by
  apply HomologicalComplex.to_single_hom_ext
  rw [HomologicalComplex.comp_f]
  change (𝟙 _) ≫ _ = ((-1 : ℤ) * q).negOnePow • 𝟙 (K.X (-1))
  rw [Category.id_comp, HomologicalComplex.single_map_f_self,
    Linear.units_smul_comp, Category.id_comp, Linear.comp_units_smul, Iso.hom_inv_id]

/-- The same integral phase acts on the original homology coordinate. -/
@[reassoc]
theorem phase_coordinate (q : ℤ) :
    (K.verticalIntegerSignTwistHomologyIso q (-1)).hom ≫ coordinate.hom =
      (signedCoordinate q).hom ≫ (((-1 : ℤ) * q).negOnePow • 𝟙 coefficient) := by
  change homologyMap (K.verticalIntegerSignTwistIso q).hom (-1) ≫ coordinate.hom =
    (homologyMap (identityChart q).hom (-1) ≫ coordinate.hom) ≫ _
  have hp := congrArg (fun f : K.verticalIntegerSignTwist q ⟶ K =>
    homologyMap f (-1) ≫ coordinate.hom) (phase_single_map q)
  simpa only [homologyMap_comp, coordinate, Category.assoc,
    HomologicalComplex.singleObjHomologySelfIso_hom_naturality] using hp.symm

/-- The original untwisting homology reader. -/
def phaseReader (q : ℤ) : (K.verticalIntegerSignTwist q).homology (-1) ⟶ coefficient :=
  (K.verticalIntegerSignTwistHomologyIso q (-1)).hom ≫ coordinate.hom

/-- Both negative integer labels give the odd phase, so class 1 reads as 2 modulo 3. -/
theorem phaseReader_negative : phaseReader (-1) (originalClass (-1)) = 2 := by
  change ((K.verticalIntegerSignTwistHomologyIso (-1) (-1)).hom ≫ coordinate.hom) _ = 2
  rw [phase_coordinate]
  change ((-1 : ℤ) * (-1 : ℤ)).negOnePow •
    ((signedCoordinate (-1)).hom (originalClass (-1))) = (2 : ZMod 3)
  rw [originalClass_coordinate, show ((-1 : ℤ) * (-1 : ℤ)).negOnePow = -1 by decide]
  change (-1 : ℤ) • (1 : ZMod 3) = 2
  norm_num

/-- An even horizontal degree retains the negative row's original class 1. -/
theorem phaseReader_even : phaseReader 2 (originalClass 2) = 1 := by
  change ((K.verticalIntegerSignTwistHomologyIso 2 (-1)).hom ≫ coordinate.hom) _ = 1
  rw [phase_coordinate]
  change ((-1 : ℤ) * 2).negOnePow •
    ((signedCoordinate 2).hom (originalClass 2)) = (1 : ZMod 3)
  rw [originalClass_coordinate, show ((-1 : ℤ) * 2).negOnePow = 1 by decide, one_smul]

local notation "Φ" => CochainComplex.mapVerticalIntegerSignTwistHomologyIso K H
local notation "cmp" => (K.sc (-1)).mapHomologyIso H

/-- The exact target carries the same original signed class through the native comparison. -/
def targetClass (q : ℤ) : ((HC.obj K).verticalIntegerSignTwist q).homology (-1) :=
  (Φ q (-1)).hom (originalClass q)

/-- The target identity reader transports the original identity-component coordinate. -/
def targetIdentityReader (q : ℤ) :
    ((HC.obj K).verticalIntegerSignTwist q).homology (-1) ⟶ H.obj coefficient :=
  (Φ q (-1)).inv ≫ H.map (signedCoordinate q).hom

/-- The native target untwisting reader preserves the original homology coordinate. -/
def targetPhaseReader (q : ℤ) :
    ((HC.obj K).verticalIntegerSignTwist q).homology (-1) ⟶ H.obj coefficient :=
  ((HC.obj K).verticalIntegerSignTwistHomologyIso q (-1)).hom ≫ cmp.hom ≫ H.map coordinate.hom

/-- The target identity reader reads the same original class as 1. -/
theorem targetIdentityReader_class (q : ℤ) : targetIdentityReader q (targetClass q) = 1 := by
  have hi := congrArg (fun f : H.obj ((K.verticalIntegerSignTwist q).homology (-1)) ⟶
      H.obj ((K.verticalIntegerSignTwist q).homology (-1)) => f (originalClass q))
    (Φ q (-1)).hom_inv_id
  change (signedCoordinate q).hom ((Φ q (-1)).inv ((Φ q (-1)).hom (originalClass q))) = 1
  rw [hi]
  exact originalClass_coordinate q

/-- The actual exact-target square relates the target reader to the original reader. -/
@[reassoc]
theorem targetPhaseReader_square (q : ℤ) :
    (Φ q (-1)).hom ≫ targetPhaseReader q = H.map (phaseReader q) := by
  have hs := CochainComplex.mapVerticalIntegerSignTwistHomologyIso_untwist K H q (-1)
  have hr := congrArg (fun f => f ≫ cmp.hom ≫ H.map coordinate.hom) hs
  simpa only [targetPhaseReader, phaseReader, Category.assoc,
    Iso.inv_hom_id_assoc, ← Functor.map_comp] using hr

/-- Exact target transport retains the odd negative-degree readout 2. -/
theorem targetPhaseReader_negative : targetPhaseReader (-1) (targetClass (-1)) = 2 := by
  have hr := congrArg (fun f => f (originalClass (-1))) (targetPhaseReader_square (-1))
  exact hr.trans phaseReader_negative

/-- The negative untwisting reader is distinct from the identity-component reader. -/
theorem targetPhaseReader_ne_identity : targetPhaseReader (-1) ≠ targetIdentityReader (-1) := by
  intro he
  have hr := congrArg (fun f => f (targetClass (-1))) he
  rw [targetPhaseReader_negative, targetIdentityReader_class] at hr
  exact (by decide : (2 : ZMod 3) ≠ 1) hr

/-- The same odd phase is nonzero after exact target transport. -/
theorem targetPhaseReader_ne_zero : targetPhaseReader (-1) ≠ 0 := by
  intro hz
  have hr := targetPhaseReader_negative
  rw [hz] at hr
  change (0 : ZMod 3) = 2 at hr
  exact (by decide : (2 : ZMod 3) ≠ 0) hr.symm

end MathlibExtTest.IntegerSignExactTargetZModThree
