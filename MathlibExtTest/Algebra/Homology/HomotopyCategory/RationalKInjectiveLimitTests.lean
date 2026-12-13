/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCategory.HomComplexAcyclicLimit
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Data.Rat.Cast.Order
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Ring

/-!
# A rational tower of bounded injective complexes

Each stage is the single complex of the injective integer module ℚ in
cochain degree zero. The successor maps multiply by two, with right
inverses multiplying by one half. The inverse limit is K-injective.
The compatible family `(1/2)^p` gives a homology class detected by its
original limit projections, including the values one and one half.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace RationalKInjectiveLimit

abbrev rationalModule : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℚ

/-- Divisibility proves injectivity of the integer module ℚ. -/
instance rationalModule_injective : Injective rationalModule :=
  (AddCommGrpCat.injective_as_module_iff ℚ).2 inferInstance

/-- The stage is supported in degree zero. -/
def stage : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (HomologicalComplex.single (ModuleCat.{0} ℤ) (.up ℤ) 0).obj rationalModule

instance stage_term_injective (n : ℤ) : Injective (stage.X n) := by
  by_cases hn : n = 0
  · subst n
    exact Injective.of_iso
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 rationalModule).symm inferInstance
  · exact (HomologicalComplex.isZero_single_obj_X
      (.up ℤ) 0 rationalModule n hn).injective

instance stage_bounded_below : stage.IsStrictlyGE 0 :=
  inferInstanceAs (CochainComplex.IsStrictlyGE
    ((HomologicalComplex.single (ModuleCat.{0} ℤ) (.up ℤ) 0).obj rationalModule) 0)

/-- Termwise injectivity and the native lower bound imply K-injectivity. -/
instance stage_isKInjective : stage.IsKInjective :=
  CochainComplex.isKInjective_of_injective stage 0

/-- Multiplication by a rational number is integer-linear. -/
def rationalMulMap (q : ℚ) : rationalModule ⟶ rationalModule :=
  ModuleCat.ofHom
    { toFun := fun x => q * x
      map_add' := fun x y => mul_add q x y
      map_smul' := by
        intro n x
        change q * (n • x) = n • (q * x)
        simp only [zsmul_eq_mul]
        ring }

@[simp]
theorem rationalMulMap_apply (q x : ℚ) : (rationalMulMap q).hom x = q * x := rfl

@[simp]
theorem rationalMulMap_one : rationalMulMap 1 = 𝟙 rationalModule := by
  apply ModuleCat.hom_ext
  ext x
  change (1 : ℚ) * x = x
  exact one_mul x

theorem rationalMulMap_comp (q r : ℚ) :
    rationalMulMap q ≫ rationalMulMap r = rationalMulMap (r * q) := by
  apply ModuleCat.hom_ext
  ext x
  change r * (q * x) = (r * q) * x
  exact (mul_assoc r q x).symm

/-- The scalar map on the single complex. -/
def stageMap (q : ℚ) : stage ⟶ stage :=
  (HomologicalComplex.single (ModuleCat.{0} ℤ) (.up ℤ) 0).map (rationalMulMap q)

@[simp]
theorem stageMap_one : stageMap 1 = 𝟙 stage := by
  rw [stageMap, rationalMulMap_one, Functor.map_id]

theorem stageMap_comp (q r : ℚ) :
    stageMap q ≫ stageMap r = stageMap (r * q) := by
  change (HomologicalComplex.single (ModuleCat.{0} ℤ) (.up ℤ) 0).map _ ≫
      (HomologicalComplex.single (ModuleCat.{0} ℤ) (.up ℤ) 0).map _ =
    (HomologicalComplex.single (ModuleCat.{0} ℤ) (.up ℤ) 0).map _
  rw [← Functor.map_comp, rationalMulMap_comp]

/-- The tower has multiplication-by-two successor transitions. -/
def tower : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  Functor.ofOpSequence (X := fun _ => stage) (fun _ => stageMap 2)

@[simp]
theorem tower_transition (p : ℕ) :
    tower.map (homOfLE (Nat.le_succ p)).op = stageMap 2 :=
  Functor.ofOpSequence_map_homOfLE_succ _ p

/-- One half gives right inverses of the successor transitions. -/
theorem stage_section_transition : stageMap (1 / 2) ≫ stageMap 2 = 𝟙 stage := by
  rw [stageMap_comp]
  norm_num

/-- The sections are used degreewise in the limit criterion. -/
theorem tower_graded_section (p : ℕ) (n : ℤ) :
    (stageMap (1 / 2)).f n ≫ (tower.map (homOfLE (Nat.le_succ p)).op).f n = 𝟙 _ := by
  rw [tower_transition]
  simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f]
    using congrArg (fun f : stage ⟶ stage => f.f n) stage_section_transition

/-- The inverse limit of the degreewise split rational tower is K-injective. -/
theorem tower_limit_isKInjective : (limit tower).IsKInjective :=
  CochainComplex.isKInjective_limit_of_degreewise_sections tower
    (fun _ => inferInstanceAs stage.IsKInjective)
    (fun _ n => (stageMap (1 / 2)).f n) tower_graded_section

/-- Multiplication by two gives a nonzero transition. -/
theorem stageMap_two_ne_zero : stageMap 2 ≠ 0 := by
  intro h
  have h' : rationalMulMap 2 = 0 :=
    (HomologicalComplex.single (ModuleCat.{0} ℤ) (.up ℤ) 0).map_injective
      (by simpa only [stageMap, Functor.map_zero] using h)
  have hx := congrArg (fun f : rationalModule ⟶ rationalModule => f.hom (1 : ℚ)) h'
  change (2 : ℚ) * 1 = 0 at hx
  norm_num at hx

theorem stageMap_two_ne_id : stageMap 2 ≠ 𝟙 stage := by
  intro h
  have h' : rationalMulMap 2 = 𝟙 rationalModule :=
    (HomologicalComplex.single (ModuleCat.{0} ℤ) (.up ℤ) 0).map_injective
      (by simpa only [stageMap, Functor.map_id] using h)
  have hx := congrArg (fun f : rationalModule ⟶ rationalModule => f.hom (1 : ℚ)) h'
  change (2 : ℚ) * 1 = 1 at hx
  norm_num at hx

/-- The same rational family supplies all compatible tower coordinates. -/
def coordinate (p : ℕ) : ℚ := (1 / 2) ^ p

@[simp]
theorem coordinate_step (p : ℕ) : 2 * coordinate (p + 1) = coordinate p := by
  dsimp [coordinate]
  rw [pow_succ]
  ring

/-- A cone built from the original scalar maps and their successor compatibility. -/
def compatibleCone : Cone tower where
  pt := stage
  π := NatTrans.ofOpSequence
    (F := (Functor.const ℕᵒᵖ).obj stage) (G := tower)
    (fun p => stageMap (coordinate p)) (fun p => by
      change 𝟙 stage ≫ stageMap (coordinate p) =
        stageMap (coordinate (p + 1)) ≫ tower.map (homOfLE (Nat.le_succ p)).op
      rw [Category.id_comp, tower_transition, stageMap_comp, coordinate_step])

/-- The universal lift of the compatible rational family. -/
def compatibleLift : stage ⟶ limit tower := limit.lift tower compatibleCone

@[reassoc]
theorem compatibleLift_π (p : ℕ) :
    compatibleLift ≫ limit.π tower (op p) = stageMap (coordinate p) :=
  limit.lift_π tower compatibleCone (op p)

/-- The cycle obtained from the degree-zero unit in ℚ. -/
def unitCycle : rationalModule ⟶ stage.cycles 0 :=
  stage.liftCycles (HomologicalComplex.singleObjXSelf (.up ℤ) 0 rationalModule).inv
    1 ((ComplexShape.up ℤ).next_eq' (by rfl)) (by rw [HomologicalComplex.single_obj_d, comp_zero])

/-- The class is defined by the original homology projection of that cycle. -/
def unitClass : rationalModule ⟶ stage.homology 0 := unitCycle ≫ stage.homologyπ 0

/-- The class is carried to the native limit by its actual cochain cone lift. -/
def limitClassMap : rationalModule ⟶ (limit tower).homology 0 :=
  unitClass ≫ HomologicalComplex.homologyMap compatibleLift 0

/-- The homology chart of the single complex. -/
def stageHomologyIso : stage.homology 0 ≅ rationalModule :=
  HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 rationalModule

/-- The original cycle and homology projection read as the identity of ℚ. -/
theorem unitClass_readout : unitClass ≫ stageHomologyIso.hom = 𝟙 rationalModule := by
  simp only [unitClass, stageHomologyIso, Category.assoc,
    HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom,
    HomologicalComplex.singleObjCyclesSelfIso_hom, unitCycle,
    HomologicalComplex.liftCycles_i_assoc, Iso.inv_hom_id]

/-- A reader through the original limit projection in degree zero. -/
def readout (p : ℕ) : (limit tower).homology 0 ⟶ rationalModule :=
  HomologicalComplex.homologyMap (limit.π tower (op p)) 0 ≫ stageHomologyIso.hom

@[reassoc]
theorem limitClassMap_readout (p : ℕ) :
    limitClassMap ≫ readout p = rationalMulMap (coordinate p) := by
  calc
    limitClassMap ≫ readout p =
        unitClass ≫ HomologicalComplex.homologyMap
          (compatibleLift ≫ limit.π tower (op p)) 0 ≫ stageHomologyIso.hom := by
      simp only [limitClassMap, readout, HomologicalComplex.homologyMap_comp, Category.assoc]
    _ = unitClass ≫ HomologicalComplex.homologyMap (stageMap (coordinate p)) 0 ≫
        stageHomologyIso.hom := by rw [compatibleLift_π]
    _ = unitClass ≫ stageHomologyIso.hom ≫ rationalMulMap (coordinate p) :=
      congrArg (fun f => unitClass ≫ f)
        (HomologicalComplex.singleObjHomologySelfIso_hom_naturality
          (.up ℤ) 0 (rationalMulMap (coordinate p)))
    _ = rationalMulMap (coordinate p) := by
      rw [← Category.assoc, unitClass_readout, Category.id_comp]

/-- The element obtained from the unit before any limit reader is applied. -/
def unitLimitClass : (limit tower).homology 0 := limitClassMap.hom (1 : ℚ)

theorem readout_unitLimitClass (p : ℕ) :
    (readout p).hom unitLimitClass = coordinate p := by
  change (limitClassMap ≫ readout p).hom (1 : ℚ) = coordinate p
  rw [limitClassMap_readout]
  change coordinate p * 1 = coordinate p
  exact mul_one _

theorem unitLimitClass_ne_zero : unitLimitClass ≠ 0 := by
  intro h
  have hx := readout_unitLimitClass 0
  rw [h, map_zero] at hx
  norm_num [coordinate] at hx

example : (readout 0).hom unitLimitClass = 1 := by
  simpa [coordinate] using readout_unitLimitClass 0

example : (readout 1).hom unitLimitClass = (1 / 2 : ℚ) := by
  simpa [coordinate] using readout_unitLimitClass 1

end RationalKInjectiveLimit
