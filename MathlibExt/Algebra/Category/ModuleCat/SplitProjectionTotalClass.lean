/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.SplitProjectionClasses
public import MathlibExt.Algebra.Homology.SplitProjection.Total
public import MathlibExt.Algebra.Homology.TotalComplexSingleDownNat
public import Mathlib.Algebra.Homology.Single
private import Mathlib.Tactic

/-!
# An original nonzero total class of the projection grid

The second coordinate of cell `(0,0)` is included by an actual singleton
bicomplex map. The actual second-coordinate projection is a retraction.
Their totals retain this retraction. The native singleton-total comparison
therefore computes a nonzero total homology class before any spectral or
graded comparison is used.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂
open scoped ZeroObject

universe u v

namespace ModuleCat.SplitProjection

variable {R : Type u} [Ring R] (A B : ModuleCat.{v} R)

abbrev singleRow : ChainComplex (ModuleCat.{v} R) ℕ :=
  (ChainComplex.single₀ (ModuleCat.{v} R)).obj B

def columnZeroInjection : singleRow B ⟶ column A B :=
  (ChainComplex.fromSingle₀Equiv (column A B) B).symm (inSecond A B)

def columnZeroProjection : column A B ⟶ singleRow B :=
  (ChainComplex.toSingle₀Equiv (column A B) B).symm
    ⟨second A B, by rw [column_d_one_zero]; exact projection_second A B⟩

@[simp]
theorem columnZeroInjection_f_zero : (columnZeroInjection A B).f 0 = inSecond A B :=
  ChainComplex.fromSingle₀Equiv_symm_apply_f_zero _

@[simp]
theorem columnZeroProjection_f_zero : (columnZeroProjection A B).f 0 = second A B :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

theorem columnZeroInjection_projection : columnZeroInjection A B ≫ columnZeroProjection A B =
    𝟙 (singleRow B) := by
  apply HomologicalComplex.Hom.ext
  funext q
  cases q with
  | zero =>
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
        columnZeroInjection_f_zero, columnZeroProjection_f_zero] using inSecond_second A B
  | succ q => exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 B
      (q + 1) (Nat.succ_ne_zero q)).eq_of_src _ _

theorem columnProjection_columnZeroProjection :
    columnProjection ≫ columnZeroProjection A B = 0 := by
  apply HomologicalComplex.Hom.ext
  funext q
  cases q with
  | zero =>
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f,
        columnProjection_f_zero, columnZeroProjection_f_zero] using projection_second A B
  | succ q => exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 B
      (q + 1) (Nat.succ_ne_zero q)).eq_of_tgt _ _

variable {A B} {A' B' : ModuleCat.{v} R}

@[reassoc]
theorem columnZeroInjection_naturality (f : A ⟶ A') (g : B ⟶ B') :
    (ChainComplex.single₀ (ModuleCat.{v} R)).map g ≫ columnZeroInjection A' B' =
      columnZeroInjection A B ≫ columnMap f g := by
  apply HomologicalComplex.Hom.ext
  funext q
  cases q with
  | zero =>
      simpa only [HomologicalComplex.comp_f, columnZeroInjection_f_zero,
        columnMap_f_zero, ChainComplex.single₀_map_f_zero] using (inSecond_productMap f g).symm
  | succ q => exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 B
      (q + 1) (Nat.succ_ne_zero q)).eq_of_src _ _

@[reassoc]
theorem columnZeroProjection_naturality (f : A ⟶ A') (g : B ⟶ B') :
    columnMap f g ≫ columnZeroProjection A' B' =
      columnZeroProjection A B ≫ (ChainComplex.single₀ (ModuleCat.{v} R)).map g := by
  apply HomologicalComplex.Hom.ext
  funext q
  cases q with
  | zero =>
      simpa only [HomologicalComplex.comp_f, columnZeroProjection_f_zero,
        columnMap_f_zero, ChainComplex.single₀_map_f_zero] using productMap_second f g
  | succ q => exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 B'
      (q + 1) (Nat.succ_ne_zero q)).eq_of_tgt _ _

variable (A B)

/-- The native singleton bicomplex obtained by putting its row in inner degree zero. -/
abbrev singleGrid : HomologicalComplex₂ (ModuleCat.{v} R) (ComplexShape.down ℕ)
    (ComplexShape.down ℕ) :=
  ((ChainComplex.single₀ (ModuleCat.{v} R)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (singleRow B)

theorem singleGrid_X_isZero_succ (p : ℕ) : IsZero ((singleGrid B).X (p + 1)) := by
  change IsZero ((ChainComplex.single₀ (ModuleCat.{v} R)).obj (0 : ModuleCat.{v} R))
  exact (ChainComplex.single₀ (ModuleCat.{v} R)).map_isZero (isZero_zero _)

@[simp]
theorem singleGrid_d_zero (p p' : ℕ) : (singleGrid B).d p p' = 0 := by
  simp [singleGrid, singleRow]

def singleGridInjectionComponent : ∀ p : ℕ, (singleGrid B).X p ⟶ (grid A B).X p
  | 0 => columnZeroInjection A B
  | _ + 1 => 0

def singleGridProjectionComponent : ∀ p : ℕ, (grid A B).X p ⟶ (singleGrid B).X p
  | 0 => columnZeroProjection A B
  | _ + 1 => 0

/-- The actual inclusion of the surviving cell into the original grid. -/
def singleGridInjection : singleGrid B ⟶ grid A B where
  f p := singleGridInjectionComponent A B p
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    rw [singleGrid_d_zero, zero_comp, grid_d_succ]
    cases j <;> simp [singleGridInjectionComponent, gridD]

/-- The actual second-coordinate projection onto the surviving cell. -/
def singleGridProjection : grid A B ⟶ singleGrid B where
  f p := singleGridProjectionComponent A B p
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    rw [singleGrid_d_zero, comp_zero, grid_d_succ]
    cases j with
    | zero => exact (columnProjection_columnZeroProjection A B).symm
    | succ j => simp [gridD, singleGridProjectionComponent]

theorem singleGridInjection_projection : singleGridInjection A B ≫ singleGridProjection A B =
    𝟙 (singleGrid B) := by
  apply HomologicalComplex.Hom.ext
  funext p
  cases p with
  | zero => exact columnZeroInjection_projection A B
  | succ p => exact (singleGrid_X_isZero_succ B p).eq_of_src _ _

variable {A B}

def singleGridMap (g : B ⟶ B') : singleGrid B ⟶ singleGrid B' :=
  ((ChainComplex.single₀ (ModuleCat.{v} R)).mapHomologicalComplex (ComplexShape.down ℕ)).map
    ((ChainComplex.single₀ (ModuleCat.{v} R)).map g)

@[simp]
theorem singleGridMap_f_zero (g : B ⟶ B') :
    (singleGridMap g).f 0 = (ChainComplex.single₀ (ModuleCat.{v} R)).map g := by
  change (ChainComplex.single₀ (ModuleCat.{v} R)).map
    (((ChainComplex.single₀ (ModuleCat.{v} R)).map g).f 0) = _
  rw [ChainComplex.single₀_map_f_zero]

@[reassoc]
theorem singleGridInjection_naturality (f : A ⟶ A') (g : B ⟶ B') :
    singleGridMap g ≫ singleGridInjection A' B' = singleGridInjection A B ≫ gridMap f g := by
  apply HomologicalComplex.Hom.ext
  funext p
  cases p with
  | zero =>
      simpa only [HomologicalComplex.comp_f, singleGridMap_f_zero, singleGridInjection,
        singleGridInjectionComponent, gridMap_f_zero] using columnZeroInjection_naturality f g
  | succ p => exact (singleGrid_X_isZero_succ B p).eq_of_src _ _

@[reassoc]
theorem singleGridProjection_naturality (f : A ⟶ A') (g : B ⟶ B') :
    gridMap f g ≫ singleGridProjection A' B' = singleGridProjection A B ≫ singleGridMap g := by
  apply HomologicalComplex.Hom.ext
  funext p
  cases p with
  | zero =>
      simpa only [HomologicalComplex.comp_f, singleGridMap_f_zero, singleGridProjection,
        singleGridProjectionComponent, gridMap_f_zero] using columnZeroProjection_naturality f g
  | succ p => exact (singleGrid_X_isZero_succ B' p).eq_of_tgt _ _

/-- The native degree-zero class of an actual chain-complex cycle. -/
def zeroDegreeClass (X : ChainComplex (ModuleCat.{v} R) ℕ) {T : ModuleCat.{v} R}
    (x : T ⟶ X.X 0) : T ⟶ X.homology 0 :=
  X.liftCycles x 0 ChainComplex.next_nat_zero (by rw [X.shape 0 0 (by decide), comp_zero]) ≫
    X.homologyπ 0

@[reassoc]
theorem zeroDegreeClass_naturality {X Y : ChainComplex (ModuleCat.{v} R) ℕ}
    {T T' : ModuleCat.{v} R} (φ : X ⟶ Y) (x : T ⟶ X.X 0) (y : T' ⟶ Y.X 0)
    (g : T ⟶ T') (h : x ≫ φ.f 0 = g ≫ y) :
    zeroDegreeClass X x ≫ HomologicalComplex.homologyMap φ 0 = g ≫ zeroDegreeClass Y y := by
  have hCycles : X.liftCycles x 0 ChainComplex.next_nat_zero
        (by rw [X.shape 0 0 (by decide), comp_zero]) ≫ HomologicalComplex.cyclesMap φ 0 =
      g ≫ Y.liftCycles y 0 ChainComplex.next_nat_zero
        (by rw [Y.shape 0 0 (by decide), comp_zero]) := by
    apply (cancel_mono (Y.iCycles 0)).1
    simpa only [Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.liftCycles_i_assoc, HomologicalComplex.liftCycles_i] using h
  simp only [zeroDegreeClass, Category.assoc]
  rw [HomologicalComplex.homologyπ_naturality]
  simpa only [Category.assoc] using hCycles =≫ Y.homologyπ 0

variable (A B)

/-- The original singleton cell inclusion in total degree zero. -/
def singleTotalVector : B ⟶ ((singleGrid B).total (ComplexShape.down ℕ)).X 0 :=
  (singleGrid B).ιTotal (ComplexShape.down ℕ) 0 0 0 rfl

def singleTotalClass : B ⟶ ((singleGrid B).total (ComplexShape.down ℕ)).homology 0 :=
  zeroDegreeClass _ (singleTotalVector B)

def singleRowHomologyZeroIso : (singleRow B).homology 0 ≅ B :=
  (ShortComplex.HomologyData.ofZeros ((singleRow B).sc 0)
    (by simp [singleRow]) (by simp [singleRow])).left.homologyIso

/-- The existing native singleton-total and zero-differential homology coordinates. -/
def singleTotalHomologyZeroIso : ((singleGrid B).total (ComplexShape.down ℕ)).homology 0 ≅ B :=
  HomologicalComplex.homologyMapIso (HomologicalComplex₂.single₀MapTotalIso (singleRow B)) 0 ≪≫
    singleRowHomologyZeroIso B

theorem singleTotalClass_read : singleTotalClass B ≫ (singleTotalHomologyZeroIso B).hom = 𝟙 B := by
  have hComp := HomologicalComplex₂.ιTotal_comp_single₀MapTotalIso_hom (singleRow B) 0
  have h := zeroDegreeClass_naturality (HomologicalComplex₂.single₀MapTotalIso (singleRow B)).hom
    (singleTotalVector B) (𝟙 B) (𝟙 B)
      (by simpa only [singleTotalVector, Category.id_comp] using hComp)
  have hRead := rawClass_ofZeros_read (X := singleRow B) 0 (𝟙 B)
    (by simp [singleRow]) (by simp [singleRow])
  have h' : singleTotalClass B ≫ (singleTotalHomologyZeroIso B).hom =
      zeroDegreeClass (singleRow B) (𝟙 B) ≫ (singleRowHomologyZeroIso B).hom := by
    simpa only [singleTotalClass, singleTotalHomologyZeroIso, Iso.trans_hom,
      Category.assoc, Category.id_comp] using h =≫ (singleRowHomologyZeroIso B).hom
  have hRead' : zeroDegreeClass (singleRow B) (𝟙 B) ≫ (singleRowHomologyZeroIso B).hom = 𝟙 B := by
    simpa only [singleRowHomologyZeroIso, zeroDegreeClass] using hRead
  exact h'.trans hRead'

/-- The original total cycle of cell `(0,0)`, included by the actual bicomplex map. -/
def totalZeroVector : B ⟶ ((grid A B).total (ComplexShape.down ℕ)).X 0 :=
  singleTotalVector B ≫ (total.map (singleGridInjection A B) (ComplexShape.down ℕ)).f 0

/-- The original concrete total input receives the generic native finite-fibre B-input. -/
theorem totalZeroVector_eq_generic_input :
    HomologicalComplex₂.SplitProjection.secondTotalInput A B 0 0 ≫
        (total.map (GenericComparison.gridIso A B).hom (ComplexShape.down ℕ)).f 0 =
      totalZeroVector A B := by
  have hCell : (((GenericComparison.gridIso A B).hom).f 0).f 0 =
      (productBiprodIso A B).hom := rfl
  have hSingle : ((singleGridInjection A B).f 0).f 0 = inSecond A B :=
    columnZeroInjection_f_zero A B
  have hInr : (biprod.inr : B ⟶ A ⊞ B) ≫ (productBiprodIso A B).hom = inSecond A B := by
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
      (inSecond_productBiprodIso_inv A B =≫ (productBiprodIso A B).hom).symm
  dsimp only [HomologicalComplex₂.SplitProjection.secondTotalInput,
    totalZeroVector, singleTotalVector]
  rw [HomologicalComplex₂.ιTotal_map, HomologicalComplex₂.ιTotal_map]
  simp [HomologicalComplex₂.SplitProjection.gridCellIso, hCell, hSingle, hInr, Category.assoc]

def totalZeroClass : B ⟶ ((grid A B).total (ComplexShape.down ℕ)).homology 0 :=
  zeroDegreeClass _ (totalZeroVector A B)

/-- The actual total homology reader induced by the original bicomplex projection. -/
def totalZeroReader : ((grid A B).total (ComplexShape.down ℕ)).homology 0 ⟶ B :=
  HomologicalComplex.homologyMap (total.map (singleGridProjection A B) (ComplexShape.down ℕ)) 0 ≫
    (singleTotalHomologyZeroIso B).hom

theorem totalZeroClass_eq_mapped_single : totalZeroClass A B = singleTotalClass B ≫
    HomologicalComplex.homologyMap
      (total.map (singleGridInjection A B) (ComplexShape.down ℕ)) 0 := by
  simpa only [totalZeroClass, singleTotalClass, totalZeroVector, Category.id_comp] using
    (zeroDegreeClass_naturality (total.map (singleGridInjection A B) (ComplexShape.down ℕ))
      (singleTotalVector B) (totalZeroVector A B) (𝟙 B)
        (by simp only [totalZeroVector, Category.id_comp])).symm

@[reassoc]
theorem totalZeroClass_read : totalZeroClass A B ≫ totalZeroReader A B = 𝟙 B := by
  rw [totalZeroClass_eq_mapped_single]
  simp only [totalZeroReader, Category.assoc]
  calc
    _ = singleTotalClass B ≫ HomologicalComplex.homologyMap
        (total.map (singleGridInjection A B) (ComplexShape.down ℕ) ≫
          total.map (singleGridProjection A B) (ComplexShape.down ℕ)) 0 ≫
        (singleTotalHomologyZeroIso B).hom := by
      rw [HomologicalComplex.homologyMap_comp]
      simp only [Category.assoc]
    _ = singleTotalClass B ≫ (singleTotalHomologyZeroIso B).hom := by
      rw [← total.map_comp, singleGridInjection_projection, total.map_id,
        HomologicalComplex.homologyMap_id, Category.id_comp]
    _ = 𝟙 B := singleTotalClass_read B

variable {A B}

@[reassoc]
theorem singleTotalVector_naturality (g : B ⟶ B') : singleTotalVector B ≫
    (total.map (singleGridMap g) (ComplexShape.down ℕ)).f 0 = g ≫ singleTotalVector B' := by
  simpa only [singleTotalVector, singleGridMap_f_zero, ChainComplex.single₀_map_f_zero] using
    (HomologicalComplex₂.ιTotal_map (φ := singleGridMap g) (c₁₂ := ComplexShape.down ℕ) 0 0 0 rfl)

@[reassoc]
theorem totalZeroVector_naturality (f : A ⟶ A') (g : B ⟶ B') : totalZeroVector A B ≫
    (total.map (gridMap f g) (ComplexShape.down ℕ)).f 0 = g ≫ totalZeroVector A' B' := by
  have h := congrArg (fun φ ↦ total.map φ (ComplexShape.down ℕ))
    (singleGridInjection_naturality f g).symm
  simp only [total.map_comp] at h
  have h₀ := congrArg (fun φ ↦ φ.f 0) h
  simp only [HomologicalComplex.comp_f] at h₀
  calc
    _ = singleTotalVector B ≫
        ((total.map (singleGridInjection A B) (ComplexShape.down ℕ)).f 0 ≫
          (total.map (gridMap f g) (ComplexShape.down ℕ)).f 0) := Category.assoc _ _ _
    _ = singleTotalVector B ≫
        ((total.map (singleGridMap g) (ComplexShape.down ℕ)).f 0 ≫
          (total.map (singleGridInjection A' B') (ComplexShape.down ℕ)).f 0) :=
      singleTotalVector B ≫= h₀
    _ = _ := by
      simpa only [totalZeroVector, Category.assoc] using singleTotalVector_naturality g =≫
        (total.map (singleGridInjection A' B') (ComplexShape.down ℕ)).f 0

@[reassoc]
theorem totalZeroClass_naturality (f : A ⟶ A') (g : B ⟶ B') : totalZeroClass A B ≫
    HomologicalComplex.homologyMap (total.map (gridMap f g) (ComplexShape.down ℕ)) 0 =
      g ≫ totalZeroClass A' B' :=
  zeroDegreeClass_naturality _ _ _ _ (totalZeroVector_naturality f g)

end ModuleCat.SplitProjection
