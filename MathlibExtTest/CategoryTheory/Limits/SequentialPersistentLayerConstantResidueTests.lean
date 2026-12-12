/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPersistentLayer
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOnePreservation
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Constant residue inputs and compatible persistent classes

Reduction from the integers gives a literal nonzero input to the product
of a constant `ℤ/4` module tower. The native forgetful functor transports
this input through the canonical product comparison, and the coefficient
map `×3` has readout `3`, distinct from the original readout `1`.

The constant tower has an epimorphic Roos difference, so its original
lim¹ projection kills the input. Independently, a nonzero persistent
class in a split constant quotient tower has an actual compatible lift;
its quotient and persistent-class maps are therefore zero. Both controls
use the original projections and constructed comparison maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Limits.SequentialPersistentLayer

namespace SequentialPersistentLayerConstantResidueTests

abbrev IntegerModule : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
abbrev ResidueModule : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 4)
abbrev H : ModuleCat.{0} ℤ ⥤ AddCommGrpCat.{0} := forget₂ _ _
abbrev moduleTower : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ := (Functor.const ℕᵒᵖ).obj ResidueModule

/-- The actual integer reduction map, before taking products or quotient classes. -/
def reduction : IntegerModule ⟶ ResidueModule :=
  ModuleCat.ofHom
    { Int.castAddHom (ZMod 4) with
      map_smul' := by
        intro a z
        simpa only [zsmul_eq_mul] using map_zsmul (Int.castAddHom (ZMod 4)) a z }

theorem reduction_one : reduction (1 : ℤ) = (1 : ZMod 4) := by
  simp [reduction]

/-- Every product coordinate is the same literal reduction map. -/
def moduleProductInput : IntegerModule ⟶ sequentialProduct moduleTower :=
  Pi.lift (fun _ => reduction)

def rawProductInput : H.obj (sequentialProduct moduleTower) :=
  H.map moduleProductInput (1 : ℤ)

def productInput : sequentialProduct (moduleTower ⋙ H) :=
  piComparison H (fun n : ℕ => moduleTower.obj (op n)) rawProductInput

theorem productInput_projection (n : ℕ) :
    Pi.π (fun n : ℕ => (moduleTower ⋙ H).obj (op n)) n productInput = (1 : ZMod 4) := by
  change (H.map moduleProductInput ≫
    piComparison H (fun n : ℕ => moduleTower.obj (op n)) ≫
      Pi.π (fun n : ℕ => (moduleTower ⋙ H).obj (op n)) n) (1 : ℤ) = _
  rw [piComparison_comp_π, ← H.map_comp]
  simp only [moduleProductInput, Pi.lift_π]
  exact reduction_one

theorem productInput_ne_zero : productInput ≠ 0 := by
  intro h
  have hp := productInput_projection 0
  change (Pi.π (fun n : ℕ => (moduleTower ⋙ H).obj (op n)) 0).hom productInput = 1 at hp
  rw [h, map_zero] at hp
  exact (by decide : (0 : ZMod 4) ≠ 1) hp

def moduleScalarThree : ResidueModule ⟶ ResidueModule := (3 : ℕ) • 𝟙 ResidueModule

theorem moduleScalarThree_one : moduleScalarThree (1 : ZMod 4) = (3 : ZMod 4) := by
  norm_num [moduleScalarThree, ModuleCat.hom_nsmul]

def moduleThree : moduleTower ⟶ moduleTower := (Functor.const ℕᵒᵖ).map moduleScalarThree

def coefficientProductInput : sequentialProduct (moduleTower ⋙ H) :=
  sequentialProductMap (Functor.whiskerRight moduleThree H) productInput

theorem coefficientProductInput_projection (n : ℕ) :
    Pi.π (fun n : ℕ => (moduleTower ⋙ H).obj (op n)) n coefficientProductInput =
      (3 : ZMod 4) := by
  change (sequentialProductMap (Functor.whiskerRight moduleThree H) ≫
    Pi.π (fun n : ℕ => (moduleTower ⋙ H).obj (op n)) n) productInput = _
  rw [sequentialProductMap_π]
  change H.map moduleScalarThree
    (Pi.π (fun n : ℕ => (moduleTower ⋙ H).obj (op n)) n productInput) = _
  rw [productInput_projection]
  exact moduleScalarThree_one

theorem coefficientProductInput_ne_input : coefficientProductInput ≠ productInput := by
  intro h
  have hp := coefficientProductInput_projection 0
  rw [h, productInput_projection] at hp
  exact (by decide : (1 : ZMod 4) ≠ 3) hp

/-- The constant module tower supplies epimorphic transitions; no lim¹ vanishing is assumed. -/
theorem moduleDifference_epi : Epi (sequentialDifference moduleTower) :=
  sequentialDifference_epi_of_epi_transitions moduleTower (fun n => by
    change Epi (𝟙 ResidueModule)
    infer_instance)

theorem moduleProjection_zero : sequentialLimOneπ moduleTower = 0 := by
  letI := moduleDifference_epi
  exact (isZero_sequentialLimOne_of_epi moduleTower).eq_zero_of_tgt _

def transportedClass : sequentialLimOne (moduleTower ⋙ H) :=
  (H.map (sequentialLimOneπ moduleTower) ≫
    (sequentialLimOnePreservedIso H moduleTower).hom) rawProductInput

/-- The actual forgetful comparison retains the original product input and quotient projection. -/
theorem transportedClass_projection :
    transportedClass = sequentialLimOneπ (moduleTower ⋙ H) productInput := by
  change (H.map (sequentialLimOneπ moduleTower) ≫
    (sequentialLimOnePreservedIso H moduleTower).hom) rawProductInput =
      (piComparison H (fun n : ℕ => moduleTower.obj (op n)) ≫
        sequentialLimOneπ (moduleTower ⋙ H)) rawProductInput
  exact ConcreteCategory.congr_hom (sequentialLimOnePreservedIso_π H moduleTower) rawProductInput

theorem transportedClass_zero : transportedClass = 0 := by
  unfold transportedClass
  rw [moduleProjection_zero, H.map_zero, zero_comp]
  rfl

/-- The nonidentity coefficient map commutes with the actual product and quotient comparisons. -/
theorem coefficient_transport_projection :
    H.map (sequentialLimOneπ moduleTower) ≫ H.map (sequentialLimOneMap moduleThree) ≫
        (sequentialLimOnePreservedIso H moduleTower).hom =
      piComparison H (fun n : ℕ => moduleTower.obj (op n)) ≫
        sequentialProductMap (Functor.whiskerRight moduleThree H) ≫
          sequentialLimOneπ (moduleTower ⋙ H) := by
  calc
    _ = H.map (sequentialProductMap moduleThree) ≫
        (H.map (sequentialLimOneπ moduleTower) ≫
          (sequentialLimOnePreservedIso H moduleTower).hom) := by
      rw [← Category.assoc, ← H.map_comp, sequentialLimOneπ_comp_map,
        H.map_comp, Category.assoc]
    _ = (piComparison H (fun n : ℕ => moduleTower.obj (op n)) ≫
        sequentialProductMap (Functor.whiskerRight moduleThree H)) ≫
          sequentialLimOneπ (moduleTower ⋙ H) := by
      rw [sequentialLimOnePreservedIso_π, ← Category.assoc, piComparison_sequentialProductMap]
    _ = _ := Category.assoc _ _ _

abbrev Integers : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ
abbrev Residues : AddCommGrpCat.{0} := H.obj ResidueModule
abbrev integerTower : ℕᵒᵖ ⥤ AddCommGrpCat.{0} := (Functor.const ℕᵒᵖ).obj Integers
abbrev residueTower : ℕᵒᵖ ⥤ AddCommGrpCat.{0} := (Functor.const ℕᵒᵖ).obj Residues

def constantRow : ShortComplex (ℕᵒᵖ ⥤ AddCommGrpCat.{0}) :=
  ShortComplex.mk (biprod.inl : integerTower ⟶ integerTower ⊞ residueTower)
    (biprod.snd : integerTower ⊞ residueTower ⟶ residueTower) (by simp)

theorem constantRow_shortExact : constantRow.ShortExact :=
  (ShortComplex.Splitting.ofHasBinaryBiproduct integerTower residueTower).shortExact

/-- The original constant cone retains the same residue at every cutoff. -/
def residueCone : Cone residueTower where
  pt := Residues
  π := { app := fun _ => 𝟙 Residues, naturality := by intros; simp }

/-- The actual constant cone supplies the persistent input, independently of its quotient. -/
def persistentInput : Residues ⟶ limit residueTower := limit.lift residueTower residueCone

theorem persistentInput_projection (n : ℕ) :
    persistentInput ≫ limit.π residueTower (op n) = 𝟙 Residues := by
  simp only [persistentInput, limit.lift_π, residueCone]

def persistentOne : limit residueTower := persistentInput (1 : ZMod 4)

theorem persistentOne_projection (n : ℕ) :
    limit.π residueTower (op n) persistentOne = (1 : ZMod 4) := by
  simpa only [persistentOne, AddCommGrpCat.comp_apply, AddCommGrpCat.id_apply] using
    ConcreteCategory.congr_hom (persistentInput_projection n) (1 : ZMod 4)

theorem persistentOne_ne_zero : persistentOne ≠ 0 := by
  intro h
  have hp := persistentOne_projection 0
  change (limit.π residueTower (op 0)).hom persistentOne = 1 at hp
  rw [h, map_zero] at hp
  exact (by decide : (0 : ZMod 4) ≠ 1) hp

/-- The split quotient has a genuine compatible lift of the nonzero persistent input. -/
def compatibleLift : Residues ⟶ limit constantRow.X₂ :=
  persistentInput ≫ limMap (biprod.inr : residueTower ⟶ integerTower ⊞ residueTower)

theorem compatibleLift_trace : compatibleLift ≫ limMap constantRow.g = persistentInput := by
  simp only [compatibleLift, constantRow, Category.assoc]
  rw [← Functor.map_comp, biprod.inr_snd, Functor.map_id, Category.comp_id]

theorem persistentClassMap_input_zero :
    persistentInput ≫ persistentClassMap constantRow constantRow_shortExact = 0 := by
  rw [← compatibleLift_trace, Category.assoc,
    trace_persistentClassMap_zero, comp_zero]

/-- The constructed persistent quotient kills the input because its compatible lift is explicit. -/
theorem persistentQuotient_input_zero :
    persistentInput ≫ cokernel.π (limMap constantRow.g) = 0 := by
  apply (cancel_mono (persistentQuotientIso constantRow constantRow_shortExact).hom).1
  rw [Category.assoc, persistentQuotientIso_π, persistentClassMap_input_zero, zero_comp]

theorem persistentQuotient_one_zero :
    cokernel.π (limMap constantRow.g) persistentOne = 0 := by
  simpa only [persistentOne, AddCommGrpCat.comp_apply, AddCommGrpCat.zero_apply] using
    ConcreteCategory.congr_hom persistentQuotient_input_zero (1 : ZMod 4)

end SequentialPersistentLayerConstantResidueTests
