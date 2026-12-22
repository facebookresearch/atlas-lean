/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.HomotopySquare
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Data.ZMod.Basic

/-!
# A nonidentity homotopy-square map on a Unit loop

On the actual loop shape `ComplexShape.refl Unit`, take the zero arrow
between zero-differential ZMod 4 complexes. Its native cofiber has zero
differential and has two independent homology coordinates. A specified
nonzero homotopy from zero to zero gives the cofiber shear sending the
source homology class (1,0) to (1,1). The strict identity square sends
the same class to (1,0), so the homotopy witness changes the actual map.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace HomotopyCofiberUnitLoopShear

abbrev R := ZMod 4
abbrev A : ModuleCat R := ModuleCat.of R R
abbrev c := ComplexShape.refl Unit

def X : HomologicalComplex (ModuleCat R) c where
  X _ := A
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

abbrev φ : X ⟶ X := 0
abbrev K := homotopyCofiber φ

/-- A nonzero homotopy on the actual self-related index. -/
def witness : Homotopy (φ ≫ 𝟙 X) (𝟙 X ≫ φ) where
  hom _ _ := 𝟙 A
  zero i j hij := False.elim (hij (Subsingleton.elim j i))
  comm j := by
    simp [φ, X, HomologicalComplex.dNext, HomologicalComplex.prevD]

/-- The public arbitrary-shape homotopy-square map. -/
def shear : K ⟶ K := mapOfHomotopyAnyShape witness

theorem d_zero : K.d () () = 0 := by
  change HomologicalComplex.homotopyCofiber.d φ () () = 0
  simp [HomologicalComplex.homotopyCofiber.d, φ, X]

/-- The chart uses the native cycle quotient, cycle inclusion and cofiber
biproduct identification; its two coordinates are actual homology coordinates. -/
def detectorIso : K.homology () ≅ A ⊞ A :=
  (K.isoHomologyπ () () (Subsingleton.elim _ _) d_zero).symm ≪≫
    K.iCyclesIso () () (Subsingleton.elim _ _) d_zero ≪≫
      XIsoBiprod φ () () rfl

@[reassoc (attr := simp)]
theorem homologyπ_detectorIso_hom :
    K.homologyπ () ≫ detectorIso.hom = K.iCycles () ≫ (XIsoBiprod φ () () rfl).hom := by
  simp [detectorIso, Category.assoc]

def sourceCycle : A ⟶ K.cycles () :=
  K.liftCycles (inlX φ () () rfl) () (Subsingleton.elim _ _) (by rw [d_zero]; simp)

def classMap : A ⟶ K.homology () := sourceCycle ≫ K.homologyπ ()
def classOne : K.homology () := classMap (1 : R)

theorem classMap_source_readout :
    classMap ≫ detectorIso.hom ≫ (biprod.fst : A ⊞ A ⟶ A) = 𝟙 A := by
  unfold classMap
  rw [Category.assoc, homologyπ_detectorIso_hom_assoc]
  simp [sourceCycle, Category.assoc]

theorem classMap_target_readout :
    classMap ≫ detectorIso.hom ≫ (biprod.snd : A ⊞ A ⟶ A) = 0 := by
  unfold classMap
  rw [Category.assoc, homologyπ_detectorIso_hom_assoc]
  simp [sourceCycle, Category.assoc]

theorem classMap_shear_source_readout :
    classMap ≫ HomologicalComplex.homologyMap shear () ≫
      detectorIso.hom ≫ (biprod.fst : A ⊞ A ⟶ A) = 𝟙 A := by
  unfold classMap
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality_assoc,
    homologyπ_detectorIso_hom_assoc, HomologicalComplex.cyclesMap_i_assoc]
  simp [sourceCycle, shear, witness, X, Category.assoc,
    Preadditive.add_comp, Preadditive.comp_add]

theorem classMap_shear_target_readout :
    classMap ≫ HomologicalComplex.homologyMap shear () ≫
      detectorIso.hom ≫ (biprod.snd : A ⊞ A ⟶ A) = 𝟙 A := by
  unfold classMap
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality_assoc,
    homologyπ_detectorIso_hom_assoc, HomologicalComplex.cyclesMap_i_assoc]
  simp [sourceCycle, shear, witness, X, Category.assoc,
    Preadditive.add_comp, Preadditive.comp_add]

theorem source_value : (biprod.fst : A ⊞ A ⟶ A) (detectorIso.hom classOne) = (1 : R) := by
  have h := congrArg (fun z : A ⟶ A => z (1 : R)) classMap_source_readout
  simpa [classOne] using h

theorem target_value : (biprod.snd : A ⊞ A ⟶ A) (detectorIso.hom classOne) = (0 : R) := by
  have h := congrArg (fun z : A ⟶ A => z (1 : R)) classMap_target_readout
  simpa [classOne] using h

theorem shear_source_value : (biprod.fst : A ⊞ A ⟶ A)
    (detectorIso.hom (HomologicalComplex.homologyMap shear () classOne)) = (1 : R) := by
  have h := congrArg (fun z : A ⟶ A => z (1 : R)) classMap_shear_source_readout
  simpa [classOne] using h

theorem shear_target_value : (biprod.snd : A ⊞ A ⟶ A)
    (detectorIso.hom (HomologicalComplex.homologyMap shear () classOne)) = (1 : R) := by
  have h := congrArg (fun z : A ⟶ A => z (1 : R)) classMap_shear_target_readout
  simpa [classOne] using h

/-- Two specified shear squares compose through the public homotopy-square map. -/
def doubleShear : K ⟶ K :=
  mapOfHomotopyAnyShape (compSquareHomotopy witness witness)

theorem doubleShear_eq : doubleShear = shear ≫ shear :=
  mapOfHomotopyAnyShape_comp witness witness

theorem classMap_doubleShear_target_readout :
    classMap ≫ HomologicalComplex.homologyMap doubleShear () ≫
      detectorIso.hom ≫ (biprod.snd : A ⊞ A ⟶ A) = 𝟙 A + 𝟙 A := by
  unfold classMap
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality_assoc,
    homologyπ_detectorIso_hom_assoc, HomologicalComplex.cyclesMap_i_assoc]
  simp [sourceCycle, doubleShear, compSquareHomotopy_hom, witness, X,
    Category.assoc, Preadditive.add_comp, Preadditive.comp_add]

theorem doubleShear_target_value : (biprod.snd : A ⊞ A ⟶ A)
    (detectorIso.hom (HomologicalComplex.homologyMap doubleShear () classOne)) = (2 : R) := by
  have h := congrArg (fun z : A ⟶ A => z (1 : R)) classMap_doubleShear_target_readout
  simpa [classOne] using h

example : (biprod.snd : A ⊞ A ⟶ A)
    (detectorIso.hom (HomologicalComplex.homologyMap (shear ≫ shear) () classOne)) = (2 : R) := by
  rw [← doubleShear_eq]
  exact doubleShear_target_value

example : HomologicalComplex.homologyMap shear () classOne ≠ classOne := by
  intro h
  have ht := shear_target_value
  rw [h, target_value] at ht
  exact (by decide : (0 : R) ≠ 1) ht

example : shear ≠ 𝟙 K := by
  intro h
  have ht := shear_target_value
  rw [h, HomologicalComplex.homologyMap_id] at ht
  have ht' : (biprod.snd : A ⊞ A ⟶ A) (detectorIso.hom classOne) = (1 : R) := by
    simpa using ht
  rw [target_value] at ht'
  exact (by decide : (0 : R) ≠ 1) ht'

example : classOne ≠ 0 := by
  intro h
  have hs := source_value
  rw [h] at hs
  have hz : (1 : R) = 0 := hs.symm.trans (by simp)
  exact (by decide : (1 : R) ≠ 0) hz

example : ¬ ∀ i j : Unit, ¬ c.Rel i j := by
  intro h
  exact h () () rfl

end HomotopyCofiberUnitLoopShear
