/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.ConnesCoordinates
public import MathlibExt.Algebra.Homology.MixedComplex.ConnesHomologyComparison
public import MathlibExt.Algebra.Homology.MixedComplex.ConnesPeriodicityComparison
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# A nonzero positive Connes class under exact restriction of scalars

For A=(ZMod 2)[X] over the integers, restriction has its native finite-limit
and finite-colimit preservation. The positive-column Connes class of X in
degree two is decoded independently by coefficient one. The actual native
homology comparison reads back the original A-class, and the actual
periodicity comparison sends this nonzero positive input to the original
column-zero class with the same independent coefficient readout.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open CategoryTheory.Preadditive HomologicalComplex

namespace MixedComplexConnesRestrictionTests

abbrev A := Polynomial (ZMod 2)
def scalarMap : ℤ →+* A := Int.castRingHom A
abbrev restrict := ModuleCat.restrictScalars scalarMap
abbrev V := ModuleCat.of A A
abbrev RV := restrict.obj V

local instance instRestrictionPreservesHomology : restrict.PreservesHomology := by
  infer_instance

def chain : ChainComplex (ModuleCat A) ℕ where
  X _ := V
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

def M : MixedComplex (ModuleCat A) where
  underlying := chain
  B _ := 0
  B_sq _ := by simp
  B_b_zero := by simp
  anticomm _ := by simp

abbrev RM := restrict.mapMixedComplexObj M
abbrev T := RM.connesTotal

theorem original_connes_d_zero (i j : ℕ) : M.connesTotal.d i j = 0 :=
  M.connesTotal_d_eq_zero_of_operators_eq_zero (by intro i j; rfl) (by intro n; rfl) i j

theorem restricted_connes_d_zero (i j : ℕ) : T.d i j = 0 :=
  RM.connesTotal_d_eq_zero_of_operators_eq_zero
    (by intro i j; change restrict.map (0 : V ⟶ V) = 0; exact restrict.map_zero _ _)
    (by intro n; change restrict.map (0 : V ⟶ V) = 0; exact restrict.map_zero _ _) i j

/-- Integer linearity is earned from the actual coefficient additive homomorphism. -/
def coefficient (k : ℕ) : RV →ₗ[ℤ] ZMod 2 :=
  AddMonoidHom.toIntLinearMap
    { toFun p := p.coeff k
      map_zero' := by simp
      map_add' p q := by simp }

def reader (k : ℕ) : T.X 2 ⟶ ModuleCat.of ℤ (ZMod 2) :=
  RM.connesSummandProjection 1 0 1 2 rfl rfl ≫ ModuleCat.ofHom (coefficient k)

def cycleMap : RV ⟶ T.cycles 2 :=
  (T.sc 2).liftCycles (RM.connesSummandι 1 0 1 2 rfl rfl) (by
    change RM.connesSummandι 1 0 1 2 rfl rfl ≫ T.d 2 ((ComplexShape.down ℕ).next 2) = 0
    rw [restricted_connes_d_zero, comp_zero])

def classMap : RV ⟶ T.homology 2 := cycleMap ≫ T.homologyπ 2
def positiveXClass : T.homology 2 := classMap (Polynomial.X : RV)
def positiveUnitClass : T.homology 2 := classMap (1 : RV)

/-- The coefficient reader descends through the actual native homology quotient. -/
def decoder (k : ℕ) : T.homology 2 ⟶ ModuleCat.of ℤ (ZMod 2) :=
  (T.sc 2).descHomology (T.iCycles 2 ≫ reader k) (by
    change (T.sc 2).toCycles ≫ (T.sc 2).iCycles ≫ reader k = 0
    rw [← Category.assoc, ShortComplex.toCycles_i]
    change T.d ((ComplexShape.down ℕ).prev 2) 2 ≫ reader k = 0
    rw [restricted_connes_d_zero, zero_comp])

theorem classMap_decoder (k : ℕ) : classMap ≫ decoder k = ModuleCat.ofHom (coefficient k) := by
  simp only [classMap, cycleMap, decoder, HomologicalComplex.homologyπ, HomologicalComplex.iCycles,
    Category.assoc, ShortComplex.π_descHomology]
  rw [← Category.assoc, ShortComplex.liftCycles_i]
  simp only [reader, Category.assoc, RM.connesSummandι_projection_assoc, Category.id_comp]

theorem decoder_positiveXClass : decoder 1 positiveXClass = 1 := by
  have h := congrArg (fun f => f (Polynomial.X : RV)) (classMap_decoder 1)
  simpa [positiveXClass, coefficient, ModuleCat.comp_apply] using h

theorem decoder_positiveUnitClass : decoder 0 positiveUnitClass = 1 := by
  have h := congrArg (fun f => f (1 : RV)) (classMap_decoder 0)
  simpa [positiveUnitClass, coefficient, ModuleCat.comp_apply] using h

theorem positiveXClass_nonzero : positiveXClass ≠ 0 := by
  intro h
  have hx := decoder_positiveXClass
  rw [h] at hx
  norm_num at hx

theorem positiveUnitClass_nonzero : positiveUnitClass ≠ 0 := by
  intro h
  have hx := decoder_positiveUnitClass
  rw [h] at hx
  norm_num at hx

def originalCycleMap : V ⟶ M.connesTotal.cycles 2 :=
  (M.connesTotal.sc 2).liftCycles (M.connesSummandι 1 0 1 2 rfl rfl) (by
    change M.connesSummandι 1 0 1 2 rfl rfl ≫
      M.connesTotal.d 2 ((ComplexShape.down ℕ).next 2) = 0
    rw [original_connes_d_zero, comp_zero])

def originalClassMap : V ⟶ M.connesTotal.homology 2 :=
  originalCycleMap ≫ M.connesTotal.homologyπ 2

def originalXClass : M.connesTotal.homology 2 := originalClassMap (Polynomial.X : V)

/-- The actual native Connes cycle comparison carries the independent
restricted cycle map to the literal mapped original cycle map. -/
theorem cycleMap_comparison : cycleMap ≫ (MixedComplex.connesMapCyclesIso restrict M 2).hom =
    restrict.map originalCycleMap := by
  haveI : Mono (restrict.map (M.connesTotal.iCycles 2)) := inferInstance
  apply (cancel_mono (restrict.map (M.connesTotal.iCycles 2))).1
  simp only [cycleMap, originalCycleMap, Category.assoc]
  rw [MixedComplex.connesMapCyclesIso_hom_iCycles,
    ← Category.assoc, ShortComplex.liftCycles_i,
    MixedComplex.connesSummandι_connesMapTotalIso_inv,
    ← restrict.map_comp, ShortComplex.liftCycles_i]

/-- The original native homology projection gives the coefficient-class square. -/
theorem classMap_comparison : classMap ≫ (MixedComplex.connesMapHomologyIso restrict M 2).hom =
    restrict.map originalClassMap := by
  simp only [classMap, originalClassMap, Category.assoc]
  rw [MixedComplex.connes_homologyπ_mapHomologyIso,
    ← Category.assoc, cycleMap_comparison, ← restrict.map_comp]

/-- The actual native comparison reads back the original A-valued X class,
without supplying that class or its value as a hypothesis. -/
theorem native_comparison_positiveXClass :
    (MixedComplex.connesMapHomologyIso restrict M 2).hom positiveXClass = originalXClass := by
  have h := congrArg (fun f => f (Polynomial.X : RV)) classMap_comparison
  simpa [positiveXClass, originalXClass, ModuleCat.comp_apply,
    ModuleCat.restrictScalars.map_apply] using h

theorem inverse_comparison_decoder_X :
    decoder 1 ((MixedComplex.connesMapHomologyIso restrict M 2).inv originalXClass) = 1 := by
  let e := MixedComplex.connesMapHomologyIso restrict M 2
  have hi : e.inv (e.hom positiveXClass) = positiveXClass := by
    simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using
      congrArg (fun f => f positiveXClass) e.hom_inv_id
  rw [← native_comparison_positiveXClass, hi]
  exact decoder_positiveXClass

theorem originalXClass_nonzero : originalXClass ≠ 0 := by
  intro h
  let e := MixedComplex.connesMapHomologyIso restrict M 2
  have hi : e.inv (e.hom positiveXClass) = positiveXClass := by
    simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using
      congrArg (fun f => f positiveXClass) e.hom_inv_id
  rw [native_comparison_positiveXClass, h] at hi
  exact positiveXClass_nonzero (by simpa using hi.symm)

private abbrev E := ComplexShape.embeddingDown'Add (1 : ℕ) 2

def periodicityReader : (T.extend E).X 2 ⟶ ModuleCat.of ℤ (ZMod 2) :=
  (T.extendXIso E (show 0 + 2 = 2 from rfl)).hom ≫
    RM.connesSummandProjection 0 0 0 0 rfl rfl ≫ ModuleCat.ofHom (coefficient 1)

def originalRawX : restrict.obj (M.connesTotal.X 2) :=
  (M.connesSummandι 1 0 1 2 rfl rfl) (Polynomial.X : V)

/-- The chain comparison sends the actual original positive-column X input
to the same original supported coordinate after restriction. -/
theorem totalComparison_originalRawX :
    (MixedComplex.connesMapTotalIso restrict M).hom.f 2 originalRawX =
      (RM.connesSummandι 1 0 1 2 rfl rfl) (Polynomial.X : RV) := by
  have h := MixedComplex.map_connesSummandι_connesMapTotalIso_hom restrict M 1 0 1 2 rfl rfl
  simpa [originalRawX, ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply] using
    congrArg (fun f => f (Polynomial.X : RV)) h

theorem periodicity_positiveX_coordinate :
    periodicityReader (RM.connesPeriodicity.f 2
      ((RM.connesSummandι 1 0 1 2 rfl rfl) (Polynomial.X : RV))) = 1 := by
  have h := RM.connesSummandι_periodicityF 0 0 1 2 0 rfl rfl rfl
  have hp := congrArg (fun f => f ≫ RM.connesSummandProjection 0 0 0 0 rfl rfl ≫
      ModuleCat.ofHom (coefficient 1)) h
  have hx := congrArg (fun f => f (Polynomial.X : RV)) hp
  simpa [periodicityReader, MixedComplex.connesPeriodicity_f, ModuleCat.comp_apply,
    coefficient, Category.assoc] using hx

/-- The new coefficient periodicity square retains a nonzero actual X input
and independently reads one after the original two-degree periodicity shift. -/
theorem coefficient_periodicity_positiveX_coordinate :
    periodicityReader ((MixedComplex.connesMapExtendedTotalIso restrict M).hom.f 2
      (restrict.map (M.connesPeriodicity.f 2) originalRawX)) = 1 := by
  have h := congrArg (fun f => f.f 2) (MixedComplex.map_connesPeriodicity restrict M)
  have hx := congrArg (fun f => f originalRawX) h
  have hr := congrArg (fun x => periodicityReader x) hx
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    ModuleCat.comp_apply, totalComparison_originalRawX] at hr
  exact hr.trans periodicity_positiveX_coordinate

example : decoder 1 positiveXClass = 1 := decoder_positiveXClass
example : decoder 0 positiveUnitClass = 1 := decoder_positiveUnitClass
example : positiveXClass ≠ 0 := positiveXClass_nonzero
example : originalXClass ≠ 0 := originalXClass_nonzero
example : positiveUnitClass ≠ 0 := positiveUnitClass_nonzero
example : (MixedComplex.connesMapHomologyIso restrict M 2).hom positiveXClass = originalXClass :=
  native_comparison_positiveXClass
example : decoder 1 ((MixedComplex.connesMapHomologyIso restrict M 2).inv originalXClass) = 1 :=
  inverse_comparison_decoder_X
example : periodicityReader ((MixedComplex.connesMapExtendedTotalIso restrict M).hom.f 2
    (restrict.map (M.connesPeriodicity.f 2) originalRawX)) = 1 :=
  coefficient_periodicity_positiveX_coordinate

end MixedComplexConnesRestrictionTests
