/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.SplitProjectionBicomplex
public import MathlibExt.Algebra.Homology.SplitProjection.Classes
private import Mathlib.Tactic

/-!
# Original nonzero classes in the projection bicomplex

The second-axis cycle is constructed before taking homology. Its native
short-complex class is transported to the original projection column through
the actual short-complex coordinates. The native zero-differential horizontal
cycle then gives iterated homology. These are the inputs to the original
first- and second-page coordinates.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

universe u v

namespace ModuleCat.SplitProjection

variable {R : Type u} [Ring R] (A B : ModuleCat.{v} R)

/-- The original second-axis cycle in the degree-one short complex. -/
def oneCycle : B ⟶ (oneShortComplex A B).cycles :=
  (oneShortComplex A B).liftCycles (inSecond A B) (inSecond_projection A B)

/-- Its native homology class, before any column or page comparison. -/
def oneClass : B ⟶ (oneShortComplex A B).homology :=
  oneCycle A B ≫ (oneShortComplex A B).homologyπ

/-- The original second-axis cycle in the degree-zero short complex. -/
def zeroCycle : B ⟶ (zeroShortComplex A B).cycles :=
  (zeroShortComplex A B).liftCycles (inSecond A B) (by simp [zeroShortComplex])

/-- Its native degree-zero homology class before a column comparison. -/
def zeroClass : B ⟶ (zeroShortComplex A B).homology :=
  zeroCycle A B ≫ (zeroShortComplex A B).homologyπ

theorem oneClass_read : oneClass A B ≫ (oneHomologyData A B).left.homologyIso.hom = 𝟙 B := by
  let h := (oneHomologyData A B).left
  have hi := h.liftK_i (inSecond A B) (inSecond_projection A B)
  change h.liftK (inSecond A B) (inSecond_projection A B) ≫ inSecond A B = inSecond A B at hi
  have hLift : h.liftK (inSecond A B) (inSecond_projection A B) = 𝟙 B := by
    simpa only [Category.assoc, inSecond_second, Category.comp_id] using hi =≫ second A B
  change (oneShortComplex A B).liftCycles (inSecond A B) (inSecond_projection A B) ≫
    (oneShortComplex A B).homologyπ ≫ h.homologyIso.hom = 𝟙 B
  calc
    _ = (oneShortComplex A B).liftCycles (inSecond A B) (inSecond_projection A B) ≫
        h.cyclesIso.hom ≫ 𝟙 B := by
      simpa only [Category.assoc] using
        (oneShortComplex A B).liftCycles (inSecond A B) (inSecond_projection A B) ≫=
          h.homologyπ_comp_homologyIso_hom
    _ = h.liftK (inSecond A B) (inSecond_projection A B) := by
      simpa only [Category.comp_id] using h.liftCycles_comp_cyclesIso_hom
        (inSecond A B) (inSecond_projection A B)
    _ = 𝟙 B := hLift

theorem zeroClass_read : zeroClass A B ≫ (zeroHomologyData A B).left.homologyIso.hom = 𝟙 B := by
  let h := (zeroHomologyData A B).left
  let hx : inSecond A B ≫ (zeroShortComplex A B).g = 0 := by simp [zeroShortComplex]
  have hi := h.liftK_i (inSecond A B) hx
  change h.liftK (inSecond A B) hx ≫ 𝟙 (product A B) = inSecond A B at hi
  have hi' : h.liftK (inSecond A B) hx = inSecond A B := by
    simpa only [Category.comp_id] using hi
  have hLift : h.liftK (inSecond A B) hx ≫ second A B = 𝟙 B := by
    simpa only [hi'] using inSecond_second A B
  change (zeroShortComplex A B).liftCycles (inSecond A B) hx ≫
    (zeroShortComplex A B).homologyπ ≫ h.homologyIso.hom = 𝟙 B
  calc
    _ = (zeroShortComplex A B).liftCycles (inSecond A B) hx ≫
        h.cyclesIso.hom ≫ second A B := by
      simpa only [Category.assoc] using (zeroShortComplex A B).liftCycles (inSecond A B) hx ≫=
        h.homologyπ_comp_homologyIso_hom
    _ = h.liftK (inSecond A B) hx ≫ second A B := by
      simpa only [Category.assoc] using
        h.liftCycles_comp_cyclesIso_hom (inSecond A B) hx =≫ second A B
    _ = 𝟙 B := hLift

/-- The actual native one-class in the original column. -/
def columnOneClass : B ⟶ (column A B).homology 1 :=
  HomologicalComplex₂.SplitProjection.columnOneClass A B ≫
    ((HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (ComplexShape.down ℕ) 1).mapIso
      (GenericComparison.columnIso A B)).hom


/-- The actual native zero-class in the original column. -/
def columnZeroClass : B ⟶ (column A B).homology 0 :=
  HomologicalComplex₂.SplitProjection.columnZeroClass A B ≫
    ((HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (ComplexShape.down ℕ) 0).mapIso
      (GenericComparison.columnIso A B)).hom


theorem columnOneClass_read : columnOneClass A B ≫ (columnHomologyOneIso A B).hom = 𝟙 B := by
  simpa only [columnOneClass, columnHomologyOneIso, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc] using
      HomologicalComplex₂.SplitProjection.columnOneClass_read A B


theorem columnZeroClass_read : columnZeroClass A B ≫ (columnHomologyZeroIso A B).hom = 𝟙 B := by
  simpa only [columnZeroClass, columnHomologyZeroIso, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc] using
      HomologicalComplex₂.SplitProjection.columnZeroClass_read A B


/-- The original column class at either retained degree. -/
def columnClass (q : Fin 2) : B ⟶ (column A B).homology q.val := by
  fin_cases q
  · exact columnZeroClass A B
  · exact columnOneClass A B

@[reassoc]
theorem columnClass_read (q : Fin 2) : columnClass A B q ≫ (columnHomologyIso A B q).hom = 𝟙 B := by
  fin_cases q
  · exact columnZeroClass_read A B
  · exact columnOneClass_read A B

variable {A B} {A' B' : ModuleCat.{v} R}

/-- Actual coefficient naturality of the native column class. -/
@[reassoc]
theorem columnClass_naturality (f : A ⟶ A') (g : B ⟶ B') (q : Fin 2) :
    columnClass A B q ≫ HomologicalComplex.homologyMap (columnMap f g) q.val =
      g ≫ columnClass A' B' q := by
  apply (cancel_mono (columnHomologyIso A' B' q).hom).1
  simp only [Category.assoc, columnHomologyIso_hom_naturality, columnClass_read,
    columnClass_read_assoc, Category.comp_id, Category.id_comp]

/-- A native raw cycle reads as itself through zero-differential homology data. -/
theorem rawClass_ofZeros_read {X : ChainComplex (ModuleCat.{v} R) ℕ}
    {T : ModuleCat.{v} R} (p : ℕ) (x : T ⟶ X.X p)
    (hf : X.d ((ComplexShape.down ℕ).prev p) p = 0)
    (hg : X.d p ((ComplexShape.down ℕ).next p) = 0) :
    X.liftCycles x ((ComplexShape.down ℕ).next p) rfl (by rw [hg, comp_zero]) ≫
        X.homologyπ p ≫
          (ShortComplex.HomologyData.ofZeros (X.sc p) hf hg).left.homologyIso.hom = x := by
  let h := (ShortComplex.HomologyData.ofZeros (X.sc p) hf hg).left
  have hi := h.liftK_i x (by rw [hg, comp_zero])
  change h.liftK x (by rw [hg, comp_zero]) ≫ 𝟙 (X.X p) = x at hi
  have hLift : h.liftK x (by rw [hg, comp_zero]) = x := by
    simpa only [Category.comp_id] using hi
  change (X.sc p).liftCycles x (by rw [hg, comp_zero]) ≫ (X.sc p).homologyπ ≫ h.homologyIso.hom = x
  calc
    _ = (X.sc p).liftCycles x (by rw [hg, comp_zero]) ≫ h.cyclesIso.hom ≫ 𝟙 (X.X p) := by
      simpa only [Category.assoc] using
        (X.sc p).liftCycles x (by rw [hg, comp_zero]) ≫= h.homologyπ_comp_homologyIso_hom
    _ = h.liftK x (by rw [hg, comp_zero]) := by
      simpa only [Category.comp_id] using h.liftCycles_comp_cyclesIso_hom x (by rw [hg, comp_zero])
    _ = x := hLift

variable (A B)

/-- The original horizontal cycle class, using the actual column class as
input before the second-page comparison. -/
def iteratedClass (p q : Fin 2) :
    B ⟶ ((grid A B).verticalHomologyComplexOfShapes q.val).homology p.val := by
  fin_cases p
  · exact ((grid A B).verticalHomologyComplexOfShapes q.val).liftCycles (columnClass A B q)
      ((ComplexShape.down ℕ).next 0) rfl (by rw [grid_verticalHomology_d_zero, comp_zero]) ≫
        ((grid A B).verticalHomologyComplexOfShapes q.val).homologyπ 0
  · exact ((grid A B).verticalHomologyComplexOfShapes q.val).liftCycles (columnClass A B q)
      ((ComplexShape.down ℕ).next 1) rfl (by rw [grid_verticalHomology_d_zero, comp_zero]) ≫
        ((grid A B).verticalHomologyComplexOfShapes q.val).homologyπ 1

theorem iteratedClass_read (p q : Fin 2) :
    iteratedClass A B p q ≫ (gridIteratedHomologyIso A B p q).hom = 𝟙 B := by
  fin_cases p
  · have h := rawClass_ofZeros_read
      (X := (grid A B).verticalHomologyComplexOfShapes q.val) 0 (columnClass A B q)
      (grid_verticalHomology_d_zero A B q _ _) (grid_verticalHomology_d_zero A B q _ _)
    simpa only [iteratedClass, gridIteratedHomologyIso, gridIteratedHomologyData,
      Iso.trans_hom, Category.assoc, columnClass_read] using h =≫ (columnHomologyIso A B q).hom
  · have h := rawClass_ofZeros_read
      (X := (grid A B).verticalHomologyComplexOfShapes q.val) 1 (columnClass A B q)
      (grid_verticalHomology_d_zero A B q _ _) (grid_verticalHomology_d_zero A B q _ _)
    simpa only [iteratedClass, gridIteratedHomologyIso, gridIteratedHomologyData,
      Iso.trans_hom, Category.assoc, columnClass_read] using h =≫ (columnHomologyIso A B q).hom

/-- First-page input from the original native column class. -/
def firstPageClass (p q : Fin 2) : B ⟶
    (((grid A B).partialTotalSpectralObject.spectralSequence
      CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat).page 1).X
        (p.val, q.val) := by
  fin_cases p
  · exact columnClass A B q ≫ ((grid A B).partialTotalFirstPageVerticalHomologyIso 0 q.val).inv
  · exact columnClass A B q ≫ ((grid A B).partialTotalFirstPageVerticalHomologyIso 1 q.val).inv

/-- Second-page input from the original native horizontal cycle class. -/
def secondPageClass (p q : Fin 2) : B ⟶
    (((grid A B).partialTotalSpectralObject.spectralSequence
      CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat).page 2).X
        (p.val, q.val) :=
  iteratedClass A B p q ≫
    ((grid A B).partialTotalSecondPageVerticalHorizontalHomologyIso p.val q.val).inv

@[reassoc]
theorem firstPageClass_read (p q : Fin 2) :
    firstPageClass A B p q ≫ (gridFirstPageIso A B p q).hom = 𝟙 B := by
  fin_cases p <;>
    simp only [firstPageClass, gridFirstPageIso, Iso.trans_hom, Category.assoc,
      Iso.inv_hom_id_assoc, columnClass_read]

@[reassoc]
theorem secondPageClass_read (p q : Fin 2) :
    secondPageClass A B p q ≫ (gridSecondPageIso A B p q).hom = 𝟙 B := by
  simpa only [secondPageClass, gridSecondPageIso, Iso.trans_hom, Category.assoc,
    Iso.inv_hom_id_assoc] using iteratedClass_read A B p q

variable {A B}

/-- The actual first-page map takes the original class to the class of the
original second coefficient map. -/
@[reassoc]
theorem firstPageClass_naturality (f : A ⟶ A') (g : B ⟶ B') (p q : Fin 2) :
    firstPageClass A B p q ≫
        ((partialTotalSpectralSequenceMap (gridMap f g)).hom 1 (by omega)).f (p.val, q.val) =
      g ≫ firstPageClass A' B' p q := by
  apply (cancel_mono (gridFirstPageIso A' B' p q).hom).1
  simp only [Category.assoc, gridFirstPageIso_hom_naturality, firstPageClass_read,
    firstPageClass_read_assoc, Category.comp_id, Category.id_comp]

/-- The actual second-page map takes the original horizontal class to the
class of the original second coefficient map. -/
@[reassoc]
theorem secondPageClass_naturality (f : A ⟶ A') (g : B ⟶ B') (p q : Fin 2) :
    secondPageClass A B p q ≫
        ((partialTotalSpectralSequenceMap (gridMap f g)).hom 2 (by omega)).f (p.val, q.val) =
      g ≫ secondPageClass A' B' p q := by
  apply (cancel_mono (gridSecondPageIso A' B' p q).hom).1
  simp only [Category.assoc, gridSecondPageIso_hom_naturality, secondPageClass_read,
    secondPageClass_read_assoc, Category.comp_id, Category.id_comp]

end ModuleCat.SplitProjection
