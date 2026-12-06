/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import MathlibExtTest.Algebra.Homology.HomotopySquareIntegerDiskTests
public meta import Mathlib.Tactic.Ext
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Abel
public meta import Lean.Elab.Tactic.Omega

/-!
# Integer shear witnesses and an earned higher boundary

Closed degree-minus-one witnesses on zero arrows induce different shear maps
on actual cone homology. A second model uses the identity disk: the specified
degree-minus-two primitive changes the witness by a boundary and supplies an
actual cone-map homotopy.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex HomComplex
open MathlibExtTest.IntegerHomotopySquare

namespace MathlibExtTest.IntegerSquareWitnessBoundary

/-- The closed witness is formed from native single-complex evaluations. -/
def shearCochain (r : ℤ) : Cochain F G (-1) :=
  Cochain.single (σF.hom ≫ (r • 𝟙 Z) ≫ σG.inv) (-1)

lemma shearCochain_closed (r : ℤ) : δ (-1) 0 (shearCochain r) = 0 := by
  rw [shearCochain, Cochain.δ_single _ (-1) 0 (by decide) 0 1 rfl rfl]
  simp [F_d_zero, G_d_zero]

/-- The witness is chosen before constructing its cone map. -/
def shearSquare (r : ℤ) : HomologicalComplex.HomotopySquare f f where
  left := 𝟙 F
  right := 𝟙 G
  witness := (Cochain.equivHomotopy (f ≫ 𝟙 G) ((𝟙 F) ≫ f)).symm
    ⟨shearCochain r, by simp [f, shearCochain_closed]⟩

lemma shearSquare_witness (r : ℤ) :
    (shearSquare r).witness.hom 1 0 = σF.hom ≫ (r • 𝟙 Z) ≫ σG.inv := by
  simp [shearSquare, Cochain.equivHomotopy, shearCochain, Cochain.single_v]

def shearMap (r : ℤ) : mappingCone f ⟶ mappingCone f :=
  mappingCone.mapOfHomotopy (shearSquare r).witness

lemma shearMap_source_reader (r : ℤ) :
    sourceGenerator ≫ (shearMap r).f 0 ≫ sourceTargetReader₀ = r • 𝟙 Z := by
  rw [sourceGenerator, Category.assoc,
    HomologicalComplex.HomotopySquare.inl_v_mapOfHomotopy (shearSquare r) 1 0 (by omega)]
  simp [shearSquare, shearSquare_witness, sourceTargetReader₀, Category.assoc,
    Preadditive.add_comp, Preadditive.comp_add]

lemma shearClass_reader (r : ℤ) :
    sourceClass ≫ homologyMap (shearMap r) 0 ≫ sourceTargetHomologyReader = r • 𝟙 Z := by
  rw [sourceClass, Category.assoc, HomologicalComplex.homologyπ_naturality,
    Category.assoc, sourceTargetHomologyReader_π,
    ← Category.assoc, HomologicalComplex.cyclesMap_i]
  simp only [sourceCycles, HomologicalComplex.liftCycles_i_assoc, shearMap_source_reader]

lemma shearMap_composite_source_reader (r s : ℤ) :
    sourceGenerator ≫ (shearMap r ≫ shearMap s).f 0 ≫ sourceTargetReader₀ =
      (r + s) • 𝟙 Z := by
  rw [← HomologicalComplex.HomotopySquare.mapOfHomotopy_comp
    (shearSquare r) (shearSquare s)]
  rw [sourceGenerator, Category.assoc,
    HomologicalComplex.HomotopySquare.inl_v_mapOfHomotopy
      (HomologicalComplex.HomotopySquare.comp (shearSquare r) (shearSquare s))
      1 0 (by omega)]
  simp [HomologicalComplex.HomotopySquare.comp_witness_hom, shearSquare,
    shearSquare_witness, sourceTargetReader₀, Category.assoc, add_smul,
    Preadditive.add_comp, Preadditive.comp_add]

lemma zero_and_two_homology_differ :
    homologyMap (shearMap 0) 0 ≠ homologyMap (shearMap 2) 0 := by
  intro h
  have hx := congrArg (fun a => (sourceClass ≫ a ≫ sourceTargetHomologyReader).hom 1) h
  rw [shearClass_reader, shearClass_reader] at hx
  norm_num [ModuleCat.hom_zsmul] at hx

example : (sourceGenerator ≫ (shearMap 2).f 0 ≫ sourceTargetReader₀).hom 1 = (2 : ℤ) := by
  rw [shearMap_source_reader]
  simp [ModuleCat.hom_zsmul]

example : (sourceClass ≫ homologyMap (shearMap 0) 0 ≫ sourceTargetHomologyReader).hom 1 =
    (0 : ℤ) := by rw [shearClass_reader]; simp

example : (sourceClass ≫ homologyMap (shearMap 2) 0 ≫ sourceTargetHomologyReader).hom 1 =
    (2 : ℤ) := by rw [shearClass_reader]; simp [ModuleCat.hom_zsmul]

example : (sourceGenerator ≫ (shearMap 2 ≫ shearMap 3).f 0 ≫ sourceTargetReader₀).hom 1 =
    (5 : ℤ) := by rw [shearMap_composite_source_reader]; simp [ModuleCat.hom_zsmul]

example : ¬ Nonempty (Homotopy (shearMap 0) (shearMap 2)) := by
  rintro ⟨h⟩
  exact zero_and_two_homology_differ (h.homologyMap_eq 0)

/-- The odd shift acts on the specified homotopy by its actual sign. -/
example :
    (σF.inv ≫ (F.shiftFunctorObjXIso 1 0 1 rfl).inv ≫
      (HomologicalComplex.HomotopySquare.shiftSquare (shearSquare 2) 1).witness.hom 0 (-1) ≫
      (G.shiftFunctorObjXIso 1 (-1) 0 rfl).hom ≫ σG.hom).hom 1 = (-2 : ℤ) := by
  rw [HomologicalComplex.HomotopySquare.shiftSquare_witness_hom]
  simp [shearSquare_witness, shiftFunctorObjXIso,
    ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zsmul,
    Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc]

/-- A second single complex supplies a genuine degree-minus-two primitive. -/
abbrev F₂ : CochainComplex C ℤ := (HomologicalComplex.single C shape 2).obj Z
abbrev σ₂ : F₂.X 2 ≅ Z := HomologicalComplex.singleObjXSelf shape 2 Z
abbrev f₂ : F₂ ⟶ D := 0

lemma F₂_d_zero (i j : ℤ) : F₂.d i j = 0 :=
  HomologicalComplex.single_obj_d shape 2 Z i j

def primitive : Cochain F₂ D (-2) :=
  Cochain.single (σ₂.hom ≫ (3 • 𝟙 Z) ≫ σD₀.inv) (-2)

def boundaryWitness : Cochain F₂ D (-1) :=
  Cochain.single (σ₂.hom ≫ (3 • 𝟙 Z) ≫ σD₁.inv) (-1)

lemma primitive_boundary : δ (-2) (-1) primitive = boundaryWitness := by
  rw [primitive, Cochain.δ_single _ (-2) (-1) (by decide) 1 1 rfl rfl]
  simp only [F₂_d_zero, zero_comp, Cochain.single_zero, smul_zero, add_zero]
  simp only [D_d, Category.assoc, Iso.inv_hom_id_assoc, boundaryWitness]

lemma boundaryWitness_closed : δ (-1) 0 boundaryWitness = 0 := by
  rw [boundaryWitness, Cochain.δ_single _ (-1) 0 (by decide) 1 2 rfl rfl]
  simp [F₂_d_zero, D_d_zero_from_one]

def boundarySquare : HomologicalComplex.HomotopySquare f₂ f₂ where
  left := 𝟙 F₂
  right := 𝟙 D
  witness := (Cochain.equivHomotopy (f₂ ≫ 𝟙 D) ((𝟙 F₂) ≫ f₂)).symm
    ⟨boundaryWitness, by simp [f₂, boundaryWitness_closed]⟩

def zeroSquare : HomologicalComplex.HomotopySquare f₂ f₂ :=
  HomologicalComplex.HomotopySquare.ofComm (𝟙 F₂) (𝟙 D) (by simp)

lemma boundarySquare_cochain :
    Cochain.ofHomotopy boundarySquare.witness = boundaryWitness := by
  have h := (Cochain.equivHomotopy (f₂ ≫ 𝟙 D) ((𝟙 F₂) ≫ f₂)).apply_symm_apply
    ⟨boundaryWitness, by simp [f₂, boundaryWitness_closed]⟩
  exact congrArg Subtype.val h

/-- The supplied primitive earns the comparison of these two witnesses. -/
def higherCoherence : HomologicalComplex.HomotopySquare.Coherence zeroSquare boundarySquare :=
  HomologicalComplex.HomotopySquare.coherenceOfWitnessBoundary (𝟙 F₂) (𝟙 D)
    zeroSquare.witness boundarySquare.witness (-primitive) (by
      rw [δ_neg, primitive_boundary, boundarySquare_cochain]
      simp [zeroSquare, HomologicalComplex.HomotopySquare.ofComm])

def zeroMap : mappingCone f₂ ⟶ mappingCone f₂ :=
  mappingCone.mapOfHomotopy zeroSquare.witness

def boundaryMap : mappingCone f₂ ⟶ mappingCone f₂ :=
  mappingCone.mapOfHomotopy boundarySquare.witness

/-- Both class and reader are formed directly in the actual cone. -/
def higherGenerator : Z ⟶ (mappingCone f₂).X 1 :=
  σ₂.inv ≫ (mappingCone.inl f₂).v 2 1 (by omega)

lemma higherGenerator_cycle : higherGenerator ≫ (mappingCone f₂).d 1 2 = 0 := by
  rw [higherGenerator, Category.assoc,
    mappingCone.inl_v_d f₂ 2 1 3 (by omega) (by omega)]
  simp [f₂, F₂_d_zero]

def higherCycles : Z ⟶ (mappingCone f₂).cycles 1 :=
  (mappingCone f₂).liftCycles higherGenerator 2 (by simp) higherGenerator_cycle

def higherClass : Z ⟶ (mappingCone f₂).homology 1 :=
  higherCycles ≫ (mappingCone f₂).homologyπ 1

def higherReader₁ : (mappingCone f₂).X 1 ⟶ Z :=
  (mappingCone.fst f₂).1.v 1 2 rfl ≫ σ₂.hom

lemma higherReader_boundary : (mappingCone f₂).d 0 1 ≫ higherReader₁ = 0 := by
  rw [higherReader₁, ← Category.assoc, mappingCone.d_fst_v f₂ 0 1 2 rfl rfl]
  simp [F₂_d_zero]

def higherHomologyReader : (mappingCone f₂).homology 1 ⟶ Z :=
  ((mappingCone f₂).homologyIsCokernel (i := 0) (j := 1) (by simp)).desc
    (CokernelCofork.ofπ ((mappingCone f₂).iCycles 1 ≫ higherReader₁) (by
      rw [← Category.assoc, HomologicalComplex.toCycles_i]
      exact higherReader_boundary))

lemma higherHomologyReader_π :
    (mappingCone f₂).homologyπ 1 ≫ higherHomologyReader =
      (mappingCone f₂).iCycles 1 ≫ higherReader₁ := by
  dsimp only [higherHomologyReader]
  exact Cofork.IsColimit.π_desc _

lemma higherClass_reader : higherClass ≫ higherHomologyReader = 𝟙 Z := by
  rw [higherClass, Category.assoc, higherHomologyReader_π, ← Category.assoc]
  simp [higherCycles, higherGenerator, higherReader₁, Category.assoc]

example :
    (σ₂.inv ≫ primitive.v 2 0 (by omega) ≫ σD₀.hom).hom 1 = (3 : ℤ) := by
  simp [primitive, Cochain.single_v, Category.assoc, ModuleCat.hom_zsmul]

example :
    (σ₂.inv ≫ boundarySquare.witness.hom 2 1 ≫ σD₁.hom).hom 1 = (3 : ℤ) := by
  simp [boundarySquare, Cochain.equivHomotopy, boundaryWitness, Cochain.single_v,
    Category.assoc, ModuleCat.hom_zsmul]

example :
    (higherGenerator ≫ boundaryMap.f 1 ≫ (mappingCone.snd f₂).v 1 1 (add_zero 1) ≫
      σD₁.hom).hom 1 = (3 : ℤ) := by
  rw [higherGenerator, Category.assoc,
    HomologicalComplex.HomotopySquare.inl_v_mapOfHomotopy boundarySquare 2 1 (by omega)]
  simp [boundarySquare, Cochain.equivHomotopy, boundaryWitness, Cochain.single_v,
    Category.assoc, ModuleCat.hom_zsmul]

example : Homotopy zeroMap boundaryMap := higherCoherence.coneHomotopy

example : homologyMap zeroMap 1 = homologyMap boundaryMap 1 :=
  higherCoherence.homologyMap_eq 1

example : (higherClass ≫ higherHomologyReader).hom 1 = (1 : ℤ) := by
  rw [higherClass_reader]
  simp

example : higherClass.hom 1 ≠ 0 := by
  intro h
  have hp := congrArg (fun x => higherHomologyReader.hom x) h
  have hr : higherHomologyReader.hom (higherClass.hom 1) = (1 : ℤ) := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] using congrArg (fun a => a.hom 1) higherClass_reader
  rw [hr, map_zero] at hp
  norm_num at hp

/-- Both endpoint homotopies are nonzero in this comparison of identity-disk squares. -/
def endpointIdentitySquare : HomologicalComplex.HomotopySquare (𝟙 D) (𝟙 D) :=
  HomologicalComplex.HomotopySquare.ofComm (𝟙 D) (𝟙 D) (by simp)

def endpointZeroSquare : HomologicalComplex.HomotopySquare (𝟙 D) (𝟙 D) :=
  HomologicalComplex.HomotopySquare.ofComm 0 0 (by simp)

lemma diskContraction_cochain : Cochain.ofHomotopy diskContraction = diskPrimitive := by
  have h := (Cochain.equivHomotopy (𝟙 D) 0).apply_symm_apply
    ⟨diskPrimitive, by rw [diskPrimitive_boundary]; simp⟩
  exact congrArg Subtype.val h

/-- The same disk contraction on both sides earns a coherence with zero filler. -/
def endpointCoherence :
    HomologicalComplex.HomotopySquare.Coherence endpointIdentitySquare endpointZeroSquare where
  left := diskContraction
  right := diskContraction
  filler := 0
  boundary := by
    simp [endpointIdentitySquare, endpointZeroSquare,
      HomologicalComplex.HomotopySquare.ofComm]

example :
    (σD₁.inv ≫ endpointCoherence.left.hom 1 0 ≫ σD₀.hom).hom 1 = (1 : ℤ) := by
  simp [endpointCoherence, diskContraction, Cochain.equivHomotopy, diskPrimitive,
    diskBackward, Cochain.single_v, Category.assoc]

example :
    (σD₁.inv ≫ (endpointCoherence.sourcePrimitive).v 1 (-1) (by omega) ≫
      (mappingCone.fst (𝟙 D)).1.v (-1) 0 rfl ≫ σD₀.hom).hom 1 = (-1 : ℤ) := by
  simp [HomologicalComplex.HomotopySquare.Coherence.sourcePrimitive,
    endpointCoherence, diskContraction_cochain, diskPrimitive, diskBackward,
    Cochain.single_v, Cochain.comp_v, Category.assoc]

example :
    (σD₁.inv ≫ (endpointCoherence.targetPrimitive).v 1 0 (by omega) ≫
      (mappingCone.snd (𝟙 D)).v 0 0 (add_zero 0) ≫ σD₀.hom).hom 1 = (1 : ℤ) := by
  simp [HomologicalComplex.HomotopySquare.Coherence.targetPrimitive,
    endpointCoherence, diskContraction_cochain, diskPrimitive, diskBackward,
    Cochain.single_v, Cochain.comp_v, Category.assoc]

example : Homotopy (mappingCone.mapOfHomotopy endpointIdentitySquare.witness)
    (mappingCone.mapOfHomotopy endpointZeroSquare.witness) := endpointCoherence.coneHomotopy

example :
    Homotopy (mappingCone.mapOfHomotopy
        (HomologicalComplex.HomotopySquare.shiftSquare endpointIdentitySquare 1).witness)
      (mappingCone.mapOfHomotopy
        (HomologicalComplex.HomotopySquare.shiftSquare endpointZeroSquare 1).witness) :=
  endpointCoherence.shiftedConeHomotopy 1

/-- Addition and composition retain different diagonal maps but the same summed witness. -/
example :
    (sourceGenerator ≫ (mappingCone.mapOfHomotopy
        (HomologicalComplex.HomotopySquare.add (shearSquare 2) (shearSquare 3)).witness).f 0 ≫
      sourceTargetReader₀).hom 1 = (5 : ℤ) := by
  rw [sourceGenerator, Category.assoc,
    HomologicalComplex.HomotopySquare.inl_v_mapOfHomotopy]
  simp [HomologicalComplex.HomotopySquare.add, shearSquare,
    shearSquare_witness, sourceTargetReader₀, Category.assoc]

end MathlibExtTest.IntegerSquareWitnessBoundary
