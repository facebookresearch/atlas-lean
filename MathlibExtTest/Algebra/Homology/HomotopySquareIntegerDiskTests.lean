/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import MathlibExt.Algebra.Homology.HomotopyCategory.MappingConeSquareCoherence
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public meta import Mathlib.Tactic.Ext
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Abel
public meta import Lean.Elab.Tactic.Omega

/-!
# Integer values for a non-strict homotopy square into a disk

The identity disk has its nonzero differential from degree zero to degree one.
The degree-one inclusion is nonzero and has a chosen negative null homotopy.
The induced cone map sends the source generator to the cycle `(1,-1)`, whose
nonzero homology class is detected by the first-coordinate projection.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex HomComplex

namespace MathlibExtTest.IntegerHomotopySquare

abbrev C := ModuleCat.{0} ℤ
abbrev Z : C := ModuleCat.of ℤ ℤ
abbrev shape := ComplexShape.up ℤ
abbrev F : CochainComplex C ℤ := (HomologicalComplex.single C shape 1).obj Z
abbrev G : CochainComplex C ℤ := (HomologicalComplex.single C shape 0).obj Z
abbrev D : CochainComplex C ℤ := HomologicalComplex.double (𝟙 Z) (by rfl : shape.Rel 0 1)

abbrev σF : F.X 1 ≅ Z := HomologicalComplex.singleObjXSelf shape 1 Z
abbrev σG : G.X 0 ≅ Z := HomologicalComplex.singleObjXSelf shape 0 Z
abbrev σD₀ : D.X 0 ≅ Z := HomologicalComplex.doubleXIso₀ (𝟙 Z) (by rfl : shape.Rel 0 1)
abbrev σD₁ : D.X 1 ≅ Z :=
  HomologicalComplex.doubleXIso₁ (𝟙 Z) (by rfl : shape.Rel 0 1) (by omega)

lemma F_d_zero (i j : ℤ) : F.d i j = 0 :=
  HomologicalComplex.single_obj_d shape 1 Z i j

lemma G_d_zero (i j : ℤ) : G.d i j = 0 :=
  HomologicalComplex.single_obj_d shape 0 Z i j

lemma D_d_zero_from_one (j : ℤ) : D.d 1 j = 0 :=
  HomologicalComplex.double_d_eq_zero₀ (𝟙 Z) (by rfl : shape.Rel 0 1) 1 j (by omega)

lemma D_d_zero_into_zero (i : ℤ) : D.d i 0 = 0 :=
  HomologicalComplex.double_d_eq_zero₁ (𝟙 Z) (by rfl : shape.Rel 0 1) i 0 (by omega)

lemma D_d : D.d 0 1 = σD₀.hom ≫ σD₁.inv := by
  simpa only [Category.id_comp] using
    HomologicalComplex.double_d (𝟙 Z) (by rfl : shape.Rel 0 1) (by omega)

/-- The backward map of the identity disk. -/
def diskBackward : D.X 1 ⟶ D.X 0 := σD₁.hom ≫ σD₀.inv

lemma diskBackward_d : diskBackward ≫ D.d 0 1 = 𝟙 (D.X 1) := by
  simp only [diskBackward, D_d, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]

lemma d_diskBackward : D.d 0 1 ≫ diskBackward = 𝟙 (D.X 0) := by
  simp only [diskBackward, D_d, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]

/-- The contraction cochain defined by the disk differential. -/
def diskPrimitive : Cochain D D (-1) := Cochain.single diskBackward (-1)

lemma diskPrimitive_boundary : δ (-1) 0 diskPrimitive = Cochain.ofHom (𝟙 D) := by
  rw [diskPrimitive, Cochain.δ_single diskBackward (-1) 0 (by decide) 0 1 rfl rfl]
  simp only [diskBackward_d, d_diskBackward, Int.negOnePow_zero, one_smul]
  ext i
  by_cases h₀ : i = 0
  · subst i
    simp [Cochain.single_v_eq_zero, Cochain.single_v, Cochain.ofHom_v]
  · by_cases h₁ : i = 1
    · subst i
      simp [Cochain.single_v_eq_zero, Cochain.single_v, Cochain.ofHom_v]
    · have hz : IsZero (D.X i) :=
        HomologicalComplex.isZero_double_X (𝟙 Z) (by rfl : shape.Rel 0 1) i h₀ h₁
      exact hz.eq_of_src _ _

/-- The disk contraction defines a homotopy from the identity map to zero. -/
def diskContraction : Homotopy (𝟙 D) 0 :=
  (Cochain.equivHomotopy (𝟙 D) 0).symm
    ⟨diskPrimitive, by rw [diskPrimitive_boundary]; simp⟩

/-- The nonzero degree-one inclusion into the disk. -/
def ψ : F ⟶ D :=
  HomologicalComplex.mkHomFromSingle σD₁.inv (by
    intro j hj
    rw [D_d_zero_from_one, comp_zero])

lemma ψ_f_one : ψ.f 1 = σF.hom ≫ σD₁.inv :=
  HomologicalComplex.mkHomFromSingle_f _ _

lemma ψ_read_one : σF.inv ≫ ψ.f 1 ≫ σD₁.hom = 𝟙 Z := by
  simp only [ψ_f_one, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The null homotopy of the degree-one inclusion induced by the disk contraction. -/
def inclusionNullHomotopy : Homotopy ψ 0 :=
  (Homotopy.ofEq (Category.comp_id ψ).symm).trans
    ((diskContraction.compLeft ψ).trans (Homotopy.ofEq (by simp)))

abbrev f : F ⟶ G := 0

/-- A non-strict homotopy square defined by the negative null homotopy of `ψ`. -/
def diskSquare : HomologicalComplex.HomotopySquare f ψ where
  left := 𝟙 F
  right := 0
  witness :=
    (Homotopy.ofEq (by simp)).trans
      (inclusionNullHomotopy.symm.trans (Homotopy.ofEq (Category.id_comp ψ).symm))

lemma diskSquare_witness : diskSquare.witness.hom 1 0 = -(σF.hom ≫ σD₀.inv) := by
  simp [diskSquare, inclusionNullHomotopy, Homotopy.ofEq, Homotopy.trans,
    Homotopy.symm, Homotopy.compLeft, diskContraction, Cochain.equivHomotopy,
    diskPrimitive, Cochain.single_v, ψ_f_one, diskBackward, Category.assoc]

/-- The source generator defined by the shifted-source cone inclusion. -/
def sourceGenerator : Z ⟶ (mappingCone f).X 0 :=
  σF.inv ≫ (mappingCone.inl f).v 1 0 (by omega)

/-- The target cycle defined by the two cone inclusions. -/
def targetCycle : Z ⟶ (mappingCone ψ).X 0 :=
  σF.inv ≫ (mappingCone.inl ψ).v 1 0 (by omega) - σD₀.inv ≫ (mappingCone.inr ψ).f 0

lemma sourceGenerator_cycle : sourceGenerator ≫ (mappingCone f).d 0 1 = 0 := by
  rw [sourceGenerator, Category.assoc, mappingCone.inl_v_d f 1 0 2 (by omega) (by omega)]
  simp [f, F_d_zero]

lemma targetCycle_cycle : targetCycle ≫ (mappingCone ψ).d 0 1 = 0 := by
  rw [targetCycle, Preadditive.sub_comp, Category.assoc,
    mappingCone.inl_v_d ψ 1 0 2 (by omega) (by omega),
    Category.assoc, mappingCone.inr_f_d]
  simp only [F_d_zero, zero_comp, sub_zero, ψ_f_one, D_d,
    Category.assoc, Iso.inv_hom_id_assoc, sub_self]

/-- The first-coordinate projection from the target cone. -/
def targetReader₀ : (mappingCone ψ).X 0 ⟶ Z :=
  (mappingCone.fst ψ).1.v 0 1 rfl ≫ σF.hom

lemma targetCycle_reader : targetCycle ≫ targetReader₀ = 𝟙 Z := by
  simp [targetCycle, targetReader₀, Category.assoc, Preadditive.sub_comp]

lemma sourceCone_negative_zero : IsZero ((mappingCone f).X (-1)) := by
  rw [mappingCone.isZero_X_iff]
  exact ⟨HomologicalComplex.isZero_single_obj_X shape 1 Z 0 (by omega),
    HomologicalComplex.isZero_single_obj_X shape 0 Z (-1) (by omega)⟩

lemma targetCone_negative_zero : IsZero ((mappingCone ψ).X (-1)) := by
  rw [mappingCone.isZero_X_iff]
  exact ⟨HomologicalComplex.isZero_single_obj_X shape 1 Z 0 (by omega),
    HomologicalComplex.isZero_double_X (𝟙 Z) (by rfl : shape.Rel 0 1) (-1)
      (by omega) (by omega)⟩

/-- The homology classes represented by the specified source and target cycles. -/
def sourceCycles : Z ⟶ (mappingCone f).cycles 0 :=
  (mappingCone f).liftCycles sourceGenerator 1 (by simp) sourceGenerator_cycle

def targetCycles : Z ⟶ (mappingCone ψ).cycles 0 :=
  (mappingCone ψ).liftCycles targetCycle 1 (by simp) targetCycle_cycle

def sourceClass : Z ⟶ (mappingCone f).homology 0 := sourceCycles ≫ (mappingCone f).homologyπ 0

def targetClass : Z ⟶ (mappingCone ψ).homology 0 := targetCycles ≫ (mappingCone ψ).homologyπ 0

def targetHomologyReader : (mappingCone ψ).homology 0 ⟶ Z :=
  ((mappingCone ψ).homologyIsCokernel (i := -1) (j := 0) (by simp)).desc
    (CokernelCofork.ofπ ((mappingCone ψ).iCycles 0 ≫ targetReader₀) (by
      rw [← Category.assoc, HomologicalComplex.toCycles_i]
      exact targetCone_negative_zero.eq_of_src _ _))

lemma targetHomologyReader_π :
    (mappingCone ψ).homologyπ 0 ≫ targetHomologyReader =
      (mappingCone ψ).iCycles 0 ≫ targetReader₀ := by
  dsimp only [targetHomologyReader]
  exact Cofork.IsColimit.π_desc _

lemma targetClass_reader : targetClass ≫ targetHomologyReader = 𝟙 Z := by
  rw [targetClass, Category.assoc, targetHomologyReader_π, ← Category.assoc]
  simp only [targetCycles, HomologicalComplex.liftCycles_i, targetCycle_reader]

/-- The cone map defined by the chosen nonzero commutativity homotopy. -/
def coneMap : mappingCone f ⟶ mappingCone ψ := mappingCone.mapOfHomotopy diskSquare.witness

lemma generator_coneMap : sourceGenerator ≫ coneMap.f 0 = targetCycle := by
  rw [sourceGenerator, Category.assoc,
    HomologicalComplex.HomotopySquare.inl_v_mapOfHomotopy diskSquare 1 0 (by omega)]
  simp only [diskSquare, HomologicalComplex.id_f, diskSquare_witness,
    Category.id_comp, Preadditive.comp_add, Preadditive.comp_neg,
    Category.assoc, Iso.inv_hom_id_assoc, sub_eq_add_neg, targetCycle]

lemma sourceCycles_coneMap :
    sourceCycles ≫ cyclesMap coneMap 0 = targetCycles := by
  apply (cancel_mono ((mappingCone ψ).iCycles 0)).1
  simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
    sourceCycles, targetCycles, HomologicalComplex.liftCycles_i_assoc,
    HomologicalComplex.liftCycles_i, generator_coneMap]

lemma sourceClass_coneMap : sourceClass ≫ homologyMap coneMap 0 = targetClass := by
  rw [sourceClass, Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, sourceCycles_coneMap]
  rfl

lemma sourceClass_coneMap_reader :
    sourceClass ≫ homologyMap coneMap 0 ≫ targetHomologyReader = 𝟙 Z := by
  rw [← Category.assoc, sourceClass_coneMap, targetClass_reader]

/-- Coordinate formulas for the composites of the cone structure maps. -/
def sourceTargetReader₀ : (mappingCone f).X 0 ⟶ Z :=
  (mappingCone.snd f).v 0 0 (add_zero 0) ≫ σG.hom

lemma sourceTargetReader_boundary : (mappingCone f).d (-1) 0 ≫ sourceTargetReader₀ = 0 :=
  sourceCone_negative_zero.eq_of_src _ _

def sourceTargetHomologyReader : (mappingCone f).homology 0 ⟶ Z :=
  ((mappingCone f).homologyIsCokernel (i := -1) (j := 0) (by simp)).desc
    (CokernelCofork.ofπ ((mappingCone f).iCycles 0 ≫ sourceTargetReader₀) (by
      rw [← Category.assoc, HomologicalComplex.toCycles_i]
      exact sourceTargetReader_boundary))

lemma sourceTargetHomologyReader_π :
    (mappingCone f).homologyπ 0 ≫ sourceTargetHomologyReader =
      (mappingCone f).iCycles 0 ≫ sourceTargetReader₀ := by
  dsimp only [sourceTargetHomologyReader]
  exact Cofork.IsColimit.π_desc _

lemma sourceClass_target_reader_zero : sourceClass ≫ sourceTargetHomologyReader = 0 := by
  rw [sourceClass, Category.assoc, sourceTargetHomologyReader_π, ← Category.assoc]
  simp [sourceCycles, sourceGenerator, sourceTargetReader₀, Category.assoc]

example : (σD₀.inv ≫ D.d 0 1 ≫ σD₁.hom).hom 1 = (1 : ℤ) := by
  simp [D_d, Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply]

example : (σF.inv ≫ ψ.f 1 ≫ σD₁.hom).hom 1 = (1 : ℤ) := by
  rw [ψ_read_one]
  simp

example : ψ ≠ 0 := by
  intro h
  have hp := congrArg (fun a => (σF.inv ≫ a.f 1 ≫ σD₁.hom).hom 1) h
  rw [ψ_read_one] at hp
  simp at hp

example : f ≫ diskSquare.right ≠ diskSquare.left ≫ ψ := by
  intro h
  have hz : ψ = 0 := by simpa [f, diskSquare] using h.symm
  have hp := congrArg (fun a => (σF.inv ≫ a.f 1 ≫ σD₁.hom).hom 1) hz
  rw [ψ_read_one] at hp
  simp at hp

example : (σF.inv ≫ diskSquare.witness.hom 1 0 ≫ σD₀.hom).hom 1 = (-1 : ℤ) := by
  rw [diskSquare_witness]
  simp [Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply]

example : (sourceGenerator ≫ coneMap.f 0 ≫ targetReader₀).hom 2 = (2 : ℤ) := by
  rw [← Category.assoc, generator_coneMap, targetCycle_reader]
  simp

example : (sourceGenerator ≫ coneMap.f 0 ≫ (mappingCone.snd ψ).v 0 0 (add_zero 0) ≫
    σD₀.hom).hom 2 = (-2 : ℤ) := by
  rw [← Category.assoc, ← Category.assoc, generator_coneMap]
  simp [targetCycle, Category.assoc]

example : (targetClass ≫ targetHomologyReader).hom 1 = (1 : ℤ) := by
  rw [targetClass_reader]
  simp

example : targetClass.hom 1 ≠ 0 := by
  intro h
  have hp := congrArg (fun x => targetHomologyReader.hom x) h
  have hr : targetHomologyReader.hom (targetClass.hom 1) = (1 : ℤ) := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] using congrArg (fun a => a.hom 1) targetClass_reader
  rw [hr, map_zero] at hp
  norm_num at hp

example : (sourceClass ≫ homologyMap coneMap 0 ≫ targetHomologyReader).hom 2 = (2 : ℤ) := by
  rw [sourceClass_coneMap_reader]
  simp

example : (sourceClass ≫ homologyMap coneMap 0).hom 2 ≠ 0 := by
  intro h
  have hp := congrArg (fun x => targetHomologyReader.hom x) h
  have hr : targetHomologyReader.hom ((sourceClass ≫ homologyMap coneMap 0).hom 2) =
      (2 : ℤ) := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] using congrArg (fun a => a.hom 2) sourceClass_coneMap_reader
  rw [hr, map_zero] at hp
  norm_num at hp

end MathlibExtTest.IntegerHomotopySquare
