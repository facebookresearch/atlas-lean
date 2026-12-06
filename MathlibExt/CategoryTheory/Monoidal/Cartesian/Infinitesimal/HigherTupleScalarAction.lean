/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleRingMap

/-!
# Scalar action on higher infinitesimal tuples

The degree-`k+1` word equations of `Dₖ(n)` are homogeneous. Multiplying every coordinate
by an internal scalar multiplies every word by the same `(k+1)`-st power, so the coordinatewise
product defines an action of the multiplicative monoid of the ring object on the tuple locus.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (fst snd toUnit)
open scoped CommRingObj RingObj MonObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe v u

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

section Action

variable (R : C) [CommRingObj R] (k n : ℕ)
  [HasProduct (fun _ : Fin n ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R)] [HasTupleEqualizer[R,k,n]]

local notation "D" => higherInfinitesimalsTuple R k n

/-- Scaling all the coordinates multiplies each defining word by the scalar to its degree. -/
theorem prod_scaled_coord {T : C} (r : T ⟶ R) (x : T ⟶ D) (word : Fin (k + 1) → Fin n) :
    (∏ j, r * (x ≫ coord R k n (word j))) =
      r ^ (k + 1) * ∏ j, x ≫ coord R k n (word j) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Multiply each coordinate of the tuple by the scalar in the first factor. -/
def scale : R ⊗ D ⟶ D :=
  lift R k n (fun i ↦ fst R D * (snd R D ≫ coord R k n i)) (fun word ↦ by
    rw [prod_scaled_coord R k n, prod_coord R k n, mul_zero])

/-- In the `i`-th coordinate, the action is the product of the scalar and the input coordinate. -/
@[reassoc (attr := simp)]
theorem scale_coord (i : Fin n) :
    scale R k n ≫ coord R k n i = fst R D * (snd R D ≫ coord R k n i) :=
  lift_coord R k n _ _ i

/-- Scaling a generalized tuple by a generalized scalar reads as multiplication at that stage. -/
theorem lift_scale_coord {T : C} (r : T ⟶ R) (x : T ⟶ D) (i : Fin n) :
    CartesianMonoidalCategory.lift r x ≫ scale R k n ≫ coord R k n i =
      r * (x ≫ coord R k n i) := by
  rw [scale_coord, MonObj.comp_mul, CartesianMonoidalCategory.lift_fst,
    CartesianMonoidalCategory.lift_snd_assoc]

/-- Scaling by the ring unit gives the left unitor of the tuple locus. -/
@[reassoc]
theorem scale_unit : η[R] ▷ D ≫ scale R k n = (λ_ D).hom := by
  apply hom_ext R k n
  intro i
  simp [Category.assoc, MonObj.comp_mul, MonObj.one_eq_one,
    CartesianMonoidalCategory.leftUnitor_hom]

/-- The action of a scalar product equals the iterated action, using the Cartesian associator. -/
@[reassoc]
theorem scale_assoc :
    μ[R] ▷ D ≫ scale R k n = (α_ R R D).hom ≫ R ◁ scale R k n ≫ scale R k n := by
  apply hom_ext R k n
  intro i
  simp [Category.assoc, MonObj.comp_mul, MonObj.mul_eq_mul, mul_assoc]

variable {m : ℕ} [HasProduct (fun _ : Fin m ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin m ↦ R)] [HasTupleEqualizer[R,k,m]]

/-- Scaling commutes with coordinate selection, including selections that repeat labels. -/
@[reassoc]
theorem scale_select (labels : Fin m → Fin n) :
    scale R k n ≫ select R k labels = R ◁ select R k labels ≫ scale R k m := by
  apply hom_ext R k m
  intro i
  simp [Category.assoc, MonObj.comp_mul]

end Action

section RingMap

variable (k n : ℕ) {R S : CommRingObjCat C}
  [HasProduct (fun _ : Fin n ↦ R.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R.X)] [HasTupleEqualizer[R.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ S.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ S.X)] [HasTupleEqualizer[S.X,k,n]]

/-- A morphism of commutative ring objects carries the scalar action to the scalar action
on the target locus, applying the ring map to both the scalar and the tuple. -/
@[reassoc]
theorem scale_map (f : R ⟶ S) :
    scale R.X k n ≫ map k n f = (f.hom ⊗ₘ map k n f) ≫ scale S.X k n := by
  apply hom_ext S.X k n
  intro i
  simp [Category.assoc, MonObj.comp_mul, MonObj.mul_comp]

end RingMap

end CategoryTheory.higherInfinitesimalsTuple
