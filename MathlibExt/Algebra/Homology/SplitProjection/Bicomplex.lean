/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SplitProjection.Column
public import MathlibExt.Algebra.Homology.PartialTotalBicomplexFunctors
private import Mathlib.Tactic

/-!
# The split-projection 2×2 bicomplex in an arbitrary abelian category

For any abelian category, both retained columns are the native projection complex `A ⊞ B → A ⊞ B`.
The horizontal differential is the same first-coordinate projection column
map. It commutes with the vertical differential. All four cells are
the actual biproduct object, with zero objects outside these two columns and
two rows.

Column homology is the second summand, and the actual horizontal homology
map of the first-coordinate projection is zero. Thus every first and second
page object in the 2×2 square has the original second-summand coordinate.
The original bicomplex coefficient maps act there by the second map.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂
open scoped ZeroObject

universe u v

namespace HomologicalComplex₂.SplitProjection

variable {C : Type u} [Category.{v} C] [Abelian C] (A B : C)

/-- The actual two retained column objects. -/
def gridX : ℕ → ChainComplex (C) ℕ
  | 0 => column A B
  | 1 => column A B
  | _ + 2 => 0

/-- The actual horizontal projection, with zero outside the first step. -/
def gridD : ∀ n : ℕ, gridX A B (n + 1) ⟶ gridX A B n
  | 0 => columnProjection
  | _ + 1 => 0

/-- The native 2×2 bicomplex; no homology or page value is supplied. -/
def grid : HomologicalComplex₂ (C) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  ChainComplex.of (gridX A B) (gridD A B) (fun n ↦ by cases n <;> simp [gridD])

theorem grid_d_succ (n : ℕ) : (grid A B).d (n + 1) n = gridD A B n := by
  simpa only [grid] using ChainComplex.of_d (gridX A B) (gridD A B) n

@[simp]
theorem grid_d_one_zero : (grid A B).d 1 0 = columnProjection := grid_d_succ A B 0

@[simp]
theorem grid_X_zero : (grid A B).X 0 = column A B := rfl

@[simp]
theorem grid_X_one : (grid A B).X 1 = column A B := rfl

/-- Every retained cell is the original biproduct, through its literal native coordinate. -/
def gridCellIso (p q : Fin 2) : (((grid A B).X p.val).X q.val) ≅ A ⊞ B := by
  fin_cases p <;> fin_cases q <;> exact Iso.refl _

/-- The original horizontal differential at either retained row is the first projector. -/
@[simp]
theorem grid_horizontal_projection (q : Fin 2) :
    ((grid A B).d 1 0).f q.val = biprod.firstProjector A B := by
  fin_cases q <;> simp only [grid_d_one_zero, columnProjection_f_zero, columnProjection_f_one]

/-- The original vertical differential at either retained column is the first projector. -/
@[simp]
theorem grid_vertical_projection (p : Fin 2) :
    ((grid A B).X p.val).d 1 0 = biprod.firstProjector A B := by
  fin_cases p <;> simp only [grid_X_zero, grid_X_one, column_d_one_zero]

/-- The actual grid is supported in two columns and two rows. -/
theorem grid_term_bound (p q : ℕ) (h : 1 < p ∨ 1 < q) : IsZero (((grid A B).X p).X q) := by
  cases p with
  | zero =>
      have hq : 1 < q := h.resolve_left (by omega)
      exact column_X_isZero_of_gt_one A B q hq
  | succ p =>
      cases p with
      | zero =>
          have hq : 1 < q := h.resolve_left (by omega)
          exact column_X_isZero_of_gt_one A B q hq
      | succ p =>
          simpa [grid, gridX] using
            (isZero_zero : IsZero (0 : C))

variable {A B} {A' B' A'' B'' : C}

@[reassoc]
theorem columnMap_columnProjection (f : A ⟶ A') (g : B ⟶ B') :
    columnMap f g ≫ (columnProjection (A := A') (B := B')) =
      (columnProjection (A := A) (B := B)) ≫ columnMap f g := by
  simp only [columnProjection, columnMap_comp, Category.comp_id, Category.id_comp,
    comp_zero, zero_comp]

/-- The actual column maps of a coefficient pair in the two grid columns. -/
def gridMapComponent (f : A ⟶ A') (g : B ⟶ B') :
    ∀ p : ℕ, gridX A B p ⟶ gridX A' B' p
  | 0 => columnMap f g
  | 1 => columnMap f g
  | _ + 2 => 0

/-- Coefficient maps give an actual bicomplex map, commuting with both axes. -/
def gridMap (f : A ⟶ A') (g : B ⟶ B') : grid A B ⟶ grid A' B' where
  f p := gridMapComponent f g p
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    rw [grid_d_succ, grid_d_succ]
    cases j with
    | zero => exact columnMap_columnProjection f g
    | succ j => cases j <;> simp [gridD, gridMapComponent]

@[simp]
theorem gridMap_f_zero (f : A ⟶ A') (g : B ⟶ B') :
    (gridMap f g).f 0 = columnMap f g := rfl

@[simp]
theorem gridMap_f_one (f : A ⟶ A') (g : B ⟶ B') :
    (gridMap f g).f 1 = columnMap f g := rfl

/-- The actual retained-cell map is the native map of the two original summands. -/
@[reassoc]
theorem gridCellIso_hom_naturality (f : A ⟶ A') (g : B ⟶ B') (p q : Fin 2) :
    ((gridMap f g).f p.val).f q.val ≫ (gridCellIso A' B' p q).hom =
      (gridCellIso A B p q).hom ≫ biprod.map f g := by
  fin_cases p <;> fin_cases q <;>
    simp [gridCellIso, gridMap_f_zero, gridMap_f_one, columnMap_f_zero, columnMap_f_one]

/-- The inverse literal cell coordinates retain that same native summand map. -/
@[reassoc]
theorem gridCellIso_inv_naturality (f : A ⟶ A') (g : B ⟶ B') (p q : Fin 2) :
    (gridCellIso A B p q).inv ≫ ((gridMap f g).f p.val).f q.val =
      biprod.map f g ≫ (gridCellIso A' B' p q).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← gridCellIso_hom_naturality,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Zero coefficient maps give the actual zero bicomplex map. -/
@[simp]
theorem gridMap_zero : gridMap (0 : A ⟶ A') (0 : B ⟶ B') = 0 := by
  apply HomologicalComplex.Hom.ext
  funext p
  cases p with
  | zero => exact columnMap_zero
  | succ p =>
      cases p with
      | zero => exact columnMap_zero
      | succ p => rfl

@[simp]
theorem gridMap_id : gridMap (𝟙 A) (𝟙 B) = 𝟙 (grid A B) := by
  apply HomologicalComplex.Hom.ext
  funext p
  cases p with
  | zero => exact columnMap_id
  | succ p =>
      cases p with
      | zero => exact columnMap_id
      | succ p => exact (isZero_zero (ChainComplex (C) ℕ)).eq_of_src _ _

@[reassoc]
theorem gridMap_comp (f : A ⟶ A') (g : B ⟶ B') (f' : A' ⟶ A'') (g' : B' ⟶ B'') :
    gridMap f g ≫ gridMap f' g' = gridMap (f ≫ f') (g ≫ g') := by
  apply HomologicalComplex.Hom.ext
  funext p
  cases p with
  | zero => exact columnMap_comp f g f' g'
  | succ p => cases p <;> simp [gridMap, gridMapComponent, columnMap_comp]

variable (A B)

/-- The actual column homology coordinate at either of the two retained degrees. -/
def columnHomologyIso (q : Fin 2) : (column A B).homology q.val ≅ B := by
  fin_cases q
  · exact columnHomologyZeroIso A B
  · exact columnHomologyOneIso A B

variable {A B}

/-- The actual column map acts by the second coefficient in each retained degree. -/
@[reassoc]
theorem columnHomologyIso_hom_naturality (f : A ⟶ A') (g : B ⟶ B') (q : Fin 2) :
    HomologicalComplex.homologyMap (columnMap f g) q.val ≫ (columnHomologyIso A' B' q).hom =
      (columnHomologyIso A B q).hom ≫ g := by
  fin_cases q
  · exact columnHomologyZeroIso_hom_naturality f g
  · exact columnHomologyOneIso_hom_naturality f g

variable (A B)

/-- The horizontal differential on actual column homology is zero; the
original horizontal differential on the bicomplex remains the projection. -/
theorem grid_verticalHomology_d_zero (q : Fin 2) (i j : ℕ) :
    ((grid A B).verticalHomologyComplexOfShapes q.val).d i j = 0 := by
  change HomologicalComplex.homologyMap ((grid A B).d i j) q.val = 0
  by_cases hij : (ComplexShape.down ℕ).Rel i j
  · obtain rfl : i = j + 1 := hij.symm
    rw [grid_d_succ]
    cases j with
    | zero =>
        fin_cases q
        · exact columnProjection_homology_zero
        · exact columnProjection_homology_one
    | succ j => simp only [gridD, HomologicalComplex.homologyMap_zero]
  · rw [(grid A B).shape i j hij, HomologicalComplex.homologyMap_zero]

/-- The native zero-differential homology data of the actual vertical-homology complex. -/
def gridIteratedHomologyData (q : Fin 2) (p : ℕ) :
    (((grid A B).verticalHomologyComplexOfShapes q.val).sc p).HomologyData :=
  ShortComplex.HomologyData.ofZeros _ (grid_verticalHomology_d_zero A B q _ _)
    (grid_verticalHomology_d_zero A B q _ _)

/-- The actual second iterated homology coordinate at each of the four cells. -/
def gridIteratedHomologyIso (p q : Fin 2) :
    ((grid A B).verticalHomologyComplexOfShapes q.val).homology p.val ≅ B := by
  fin_cases p
  · exact (gridIteratedHomologyData A B q 0).left.homologyIso ≪≫ columnHomologyIso A B q
  · exact (gridIteratedHomologyData A B q 1).left.homologyIso ≪≫ columnHomologyIso A B q

variable {A B}

/-- Actual iterated-homology naturality under the bicomplex coefficient pair. -/
@[reassoc]
theorem gridIteratedHomologyIso_hom_naturality (f : A ⟶ A') (g : B ⟶ B') (p q : Fin 2) :
    HomologicalComplex.homologyMap (verticalHomologyComplexMapOfShapes (gridMap f g) q.val)
        p.val ≫ (gridIteratedHomologyIso A' B' p q).hom =
      (gridIteratedHomologyIso A B p q).hom ≫ g := by
  let φ := verticalHomologyComplexMapOfShapes (gridMap f g) q.val
  let γ := ShortComplex.HomologyMapData.ofZeros
    ((HomologicalComplex.shortComplexFunctor (C) (ComplexShape.down ℕ) p.val).map φ)
    (grid_verticalHomology_d_zero A B q _ _) (grid_verticalHomology_d_zero A B q _ _)
    (grid_verticalHomology_d_zero A' B' q _ _) (grid_verticalHomology_d_zero A' B' q _ _)
  have h := γ.left.homologyMap_comm
  fin_cases p
  · have hColumn := columnHomologyIso_hom_naturality f g q
    calc
      _ = (gridIteratedHomologyData A B q 0).left.homologyIso.hom ≫
          HomologicalComplex.homologyMap (columnMap f g) q.val ≫
          (columnHomologyIso A' B' q).hom := by
        simpa only [gridIteratedHomologyIso, Iso.trans_hom, Category.assoc, φ, γ] using
          h =≫ (columnHomologyIso A' B' q).hom
      _ = _ := by
        simpa only [gridIteratedHomologyIso, Iso.trans_hom, Category.assoc] using
          (gridIteratedHomologyData A B q 0).left.homologyIso.hom ≫= hColumn
  · have hColumn := columnHomologyIso_hom_naturality f g q
    calc
      _ = (gridIteratedHomologyData A B q 1).left.homologyIso.hom ≫
          HomologicalComplex.homologyMap (columnMap f g) q.val ≫
          (columnHomologyIso A' B' q).hom := by
        simpa only [gridIteratedHomologyIso, Iso.trans_hom, Category.assoc, φ, γ] using
          h =≫ (columnHomologyIso A' B' q).hom
      _ = _ := by
        simpa only [gridIteratedHomologyIso, Iso.trans_hom, Category.assoc] using
          (gridIteratedHomologyData A B q 1).left.homologyIso.hom ≫= hColumn

variable (A B)

/-- The original normalized first-page coordinate at each of the four cells. -/
def gridFirstPageIso (p q : Fin 2) :
    (((grid A B).partialTotalSpectralObject.spectralSequence
      CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat).page 1).X
        (p.val, q.val) ≅ B := by
  fin_cases p
  · exact (grid A B).partialTotalFirstPageVerticalHomologyIso 0 q.val ≪≫ columnHomologyIso A B q
  · exact (grid A B).partialTotalFirstPageVerticalHomologyIso 1 q.val ≪≫ columnHomologyIso A B q

/-- The original second-page coordinate of horizontal homology of vertical homology. -/
def gridSecondPageIso (p q : Fin 2) :
    (((grid A B).partialTotalSpectralObject.spectralSequence
      CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat).page 2).X
        (p.val, q.val) ≅ B :=
  (grid A B).partialTotalSecondPageVerticalHorizontalHomologyIso p.val q.val ≪≫
    gridIteratedHomologyIso A B p q

variable {A B}

/-- The actual native first-page map reads the second coefficient, with the
original signed-row normalization at every retained cell. -/
@[reassoc]
theorem gridFirstPageIso_hom_naturality (f : A ⟶ A') (g : B ⟶ B') (p q : Fin 2) :
    ((partialTotalSpectralSequenceMap (gridMap f g)).hom 1 (by omega)).f (p.val, q.val) ≫
        (gridFirstPageIso A' B' p q).hom = (gridFirstPageIso A B p q).hom ≫ g := by
  have h := partialTotalFirstPageVerticalHomologyIso_hom_bicomplex_naturality
    (gridMap f g) p.val q.val
  have hColumn := columnHomologyIso_hom_naturality f g q
  fin_cases p
  · calc
      _ = ((grid A B).partialTotalFirstPageVerticalHomologyIso 0 q.val).hom ≫
          HomologicalComplex.homologyMap (columnMap f g) q.val ≫
          (columnHomologyIso A' B' q).hom := by
        simpa only [gridFirstPageIso, Iso.trans_hom, Category.assoc] using
          h =≫ (columnHomologyIso A' B' q).hom
      _ = _ := by
        simpa only [gridFirstPageIso, Iso.trans_hom, Category.assoc] using
          ((grid A B).partialTotalFirstPageVerticalHomologyIso 0 q.val).hom ≫= hColumn
  · calc
      _ = ((grid A B).partialTotalFirstPageVerticalHomologyIso 1 q.val).hom ≫
          HomologicalComplex.homologyMap (columnMap f g) q.val ≫
          (columnHomologyIso A' B' q).hom := by
        simpa only [gridFirstPageIso, Iso.trans_hom, Category.assoc] using
          h =≫ (columnHomologyIso A' B' q).hom
      _ = _ := by
        simpa only [gridFirstPageIso, Iso.trans_hom, Category.assoc] using
          ((grid A B).partialTotalFirstPageVerticalHomologyIso 1 q.val).hom ≫= hColumn

/-- The actual native second-page map reads the same original second coefficient. -/
@[reassoc]
theorem gridSecondPageIso_hom_naturality (f : A ⟶ A') (g : B ⟶ B') (p q : Fin 2) :
    ((partialTotalSpectralSequenceMap (gridMap f g)).hom 2 (by omega)).f (p.val, q.val) ≫
        (gridSecondPageIso A' B' p q).hom = (gridSecondPageIso A B p q).hom ≫ g := by
  have h := partialTotalSecondPageVerticalHorizontalHomologyIso_hom_naturality
    (gridMap f g) p.val q.val
  have hIterated := gridIteratedHomologyIso_hom_naturality f g p q
  calc
    _ = ((grid A B).partialTotalSecondPageVerticalHorizontalHomologyIso p.val q.val).hom ≫
        HomologicalComplex.homologyMap (verticalHomologyComplexMapOfShapes (gridMap f g) q.val)
          p.val ≫ (gridIteratedHomologyIso A' B' p q).hom := by
      simpa only [gridSecondPageIso, Iso.trans_hom, Category.assoc] using
        h =≫ (gridIteratedHomologyIso A' B' p q).hom
    _ = _ := by
      simpa only [gridSecondPageIso, Iso.trans_hom, Category.assoc] using
        ((grid A B).partialTotalSecondPageVerticalHorizontalHomologyIso p.val q.val).hom
          ≫= hIterated

end HomologicalComplex₂.SplitProjection
