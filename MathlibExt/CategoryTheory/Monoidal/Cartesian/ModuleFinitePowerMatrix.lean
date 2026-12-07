/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePower
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.Data.Matrix.Mul

/-!
# Matrices of maps between finite powers of the regular internal module

For the left regular module, vectors are rows: the entry in row `i`, column `j` is the
`j`-th coordinate of the image of the `i`-th unit vector. At any stage an input coordinate
multiplies the restricted matrix entry on the left. Thus categorical composition has the
same order as matrix multiplication, also for noncommutative internal rings.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open scoped AddMonObj MonObj RingObj ModuleObj BigOperators

namespace CategoryTheory.ModuleObjCat.FinitePower

universe u v

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [RingObj R] (Z : ModuleObjCat R) (hZ : IsTerminal Z.X)

local notation "A" => regular R
local notation "G" => (𝟙_ C ⟶ R)
local notation "P" => power (regular R) Z

private def restrictEntry (T : C) : G →+* (T ⟶ R) :=
  ((yonedaRingObj R).map (toUnit T).op).hom

private theorem restrictEntry_apply (T : C) (a : G) :
    restrictEntry T a = toUnit T ≫ a := by rfl

/-- The carrier of the original coordinate projection for the regular module, with codomain `R`. -/
@[expose] def regularCoordinate (n : ℕ) (i : Fin n) : (P n).X ⟶ R :=
  (projection A Z n i).hom

private def basis {n : ℕ} (i : Fin n) : 𝟙_ C ⟶ (P n).X :=
  carrierLift A Z hZ n (fun j ↦ (if i = j then 1 else 0 : G))

private theorem basis_proj {n : ℕ} (i j : Fin n) :
    basis Z hZ i ≫ regularCoordinate Z n j = if i = j then (1 : G) else 0 :=
  carrierLift_projection A Z hZ n (fun k ↦ (if i = k then 1 else 0 : G)) j

/-- Read a module map as a matrix by evaluating on the actual global unit vectors. -/
def toMatrix {m n : ℕ} (f : P m ⟶ P n) : Matrix (Fin m) (Fin n) G :=
  Matrix.of fun i j ↦ basis Z hZ i ≫ f.hom ≫ regularCoordinate Z n j

private def rowValue {T : C} {m : ℕ} (x : T ⟶ (P m).X) (a : Fin m → G) : T ⟶ R :=
  ∑ i, (x ≫ regularCoordinate Z m i) * restrictEntry T (a i)

private theorem rowValue_natural {S T : C} {m : ℕ} (q : S ⟶ T) (x : T ⟶ (P m).X)
    (a : Fin m → G) : q ≫ rowValue Z x a = rowValue Z (q ≫ x) a := by
  let q' : (T ⟶ R) →+* (S ⟶ R) := ((yonedaRingObj R).map q.op).hom
  change q' (rowValue Z x a) = _
  unfold rowValue
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  change (q ≫ x ≫ regularCoordinate Z m i) * (q ≫ restrictEntry T (a i)) = _
  have h : q ≫ restrictEntry T (a i) = restrictEntry S (a i) := by
    rw [restrictEntry_apply, restrictEntry_apply, ← Category.assoc, comp_toUnit]
  rw [h, Category.assoc]

private def rowMap {m : ℕ} (a : Fin m → G) : P m ⟶ A :=
  Hom.ofPointLaws (rowValue Z (𝟙 _) a)
    (by
      intro T x y
      change ((x + y) ≫ rowValue Z (𝟙 _) a : T ⟶ R) =
        (x ≫ rowValue Z (𝟙 _) a) + (y ≫ rowValue Z (𝟙 _) a)
      rw [rowValue_natural, rowValue_natural, rowValue_natural]
      simp only [Category.comp_id, rowValue]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have e : (x + y) ≫ regularCoordinate Z m i =
          (x ≫ regularCoordinate Z m i) + (y ≫ regularCoordinate Z m i) :=
        AddMonObj.add_comp x y (projection A Z m i).hom
      rw [e, add_mul])
    (by
      intro T r x
      change ((r • x) ≫ rowValue Z (𝟙 _) a : T ⟶ R) =
        r * (x ≫ rowValue Z (𝟙 _) a)
      rw [rowValue_natural, rowValue_natural]
      simp only [Category.comp_id, rowValue, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have e : (r • x) ≫ regularCoordinate Z m i = r * (x ≫ regularCoordinate Z m i) :=
        IsModHom.map_smul (projection A Z m i).hom r x
      rw [e, mul_assoc])

/-- Construct the original module arrow from the matrix by lifting its output coordinates. -/
def ofMatrix {m n : ℕ} (a : Matrix (Fin m) (Fin n) G) : P m ⟶ P n :=
  moduleLift A Z hZ n (fun j ↦ rowMap Z (fun i ↦ a i j))

/-- At an arbitrary stage the constructed arrow evaluates its input row against the restricted
matrix. -/
theorem ofMatrix_value {T : C} {m n : ℕ} (a : Matrix (Fin m) (Fin n) G)
    (x : T ⟶ (P m).X) (j : Fin n) :
    x ≫ (ofMatrix Z hZ a).hom ≫ regularCoordinate Z n j =
      ∑ i, (x ≫ regularCoordinate Z m i) * (toUnit T ≫ a i j) := by
  let fs (k : Fin n) : (P m).X ⟶ (A).X := (rowMap Z (fun i ↦ a i k)).hom
  have h : carrierLift A Z hZ n fs ≫ regularCoordinate Z n j =
      rowValue Z (𝟙 _) (fun i ↦ a i j) := carrierLift_projection A Z hZ n fs j
  rw [ofMatrix, moduleLift_hom]
  change x ≫ carrierLift A Z hZ n fs ≫ regularCoordinate Z n j = _
  rw [h]
  rw [rowValue_natural]
  simp only [Category.comp_id, rowValue, regularCoordinate, restrictEntry_apply]

private theorem point_expansion {T : C} {m : ℕ} (x : T ⟶ (P m).X) :
    x = ∑ i : Fin m, (x ≫ regularCoordinate Z m i) • (toUnit T ≫ basis Z hZ i) := by
  apply (carrierIsLimit A Z hZ m).hom_ext
  rintro ⟨j⟩
  let p := (projection A Z m j).linearMap T
  change p x = p _
  rw [map_sum]
  simp only [map_smul]
  change x ≫ regularCoordinate Z m j =
    ∑ i : Fin m, (x ≫ regularCoordinate Z m i) *
      ((toUnit T ≫ basis Z hZ i) ≫ regularCoordinate Z m j)
  simp only [Category.assoc, basis_proj]
  simp [apply_ite, MonObj.comp_one, AddMonObj.comp_zero]

/-- The matrix read from a morphism gives its coordinates on every generalized input, not just
on global points. -/
theorem toMatrix_value {T : C} {m n : ℕ} (f : P m ⟶ P n)
    (x : T ⟶ (P m).X) (j : Fin n) :
    x ≫ f.hom ≫ regularCoordinate Z n j =
      ∑ i, (x ≫ regularCoordinate Z m i) * (toUnit T ≫ toMatrix Z hZ f i j) := by
  let p := (f ≫ projection A Z n j).linearMap T
  change p x = _
  conv_lhs => rw [point_expansion Z hZ x]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change (x ≫ regularCoordinate Z m i) *
    ((toUnit T ≫ basis Z hZ i) ≫ f.hom ≫ regularCoordinate Z n j) = _
  simp only [Category.assoc, toMatrix, Matrix.of_apply]

private theorem toMatrix_ofMatrix {m n : ℕ} (a : Matrix (Fin m) (Fin n) G) :
    toMatrix Z hZ (ofMatrix Z hZ a) = a := by
  ext i j
  change basis Z hZ i ≫ (ofMatrix Z hZ a).hom ≫ regularCoordinate Z n j = a i j
  rw [ofMatrix_value]
  simp [basis_proj, ite_mul]

private theorem ofMatrix_toMatrix {m n : ℕ} (f : P m ⟶ P n) :
    ofMatrix Z hZ (toMatrix Z hZ f) = f := by
  apply hom_ext
  apply (carrierIsLimit A Z hZ n).hom_ext
  rintro ⟨j⟩
  change (ofMatrix Z hZ (toMatrix Z hZ f)).hom ≫ regularCoordinate Z n j =
    f.hom ≫ regularCoordinate Z n j
  have h₁ := ofMatrix_value Z hZ (toMatrix Z hZ f) (𝟙 (P m).X) j
  have h₂ := toMatrix_value Z hZ f (𝟙 (P m).X) j
  simpa only [Category.id_comp] using h₁.trans h₂.symm

/-- Matrices of global scalars classify the actual arrows between the specified finite powers. -/
def matrixEquiv (m n : ℕ) : (P m ⟶ P n) ≃ Matrix (Fin m) (Fin n) G where
  toFun := toMatrix Z hZ
  invFun := ofMatrix Z hZ
  left_inv := ofMatrix_toMatrix Z hZ
  right_inv := toMatrix_ofMatrix Z hZ

/-- Composition corresponds to matrix multiplication in the row-vector convention. -/
theorem toMatrix_comp {l m n : ℕ} (f : P l ⟶ P m) (g : P m ⟶ P n) :
    toMatrix Z hZ (f ≫ g) = toMatrix Z hZ f * toMatrix Z hZ g := by
  ext i j
  change basis Z hZ i ≫ (f.hom ≫ g.hom) ≫ regularCoordinate Z n j = _
  trans (basis Z hZ i ≫ f.hom) ≫ g.hom ≫ regularCoordinate Z n j
  · simp only [Category.assoc]
  rw [toMatrix_value Z hZ g]
  simp only [toUnit_unit, Category.id_comp, Category.assoc, Matrix.mul_apply, toMatrix,
    Matrix.of_apply]

end CategoryTheory.ModuleObjCat.FinitePower
