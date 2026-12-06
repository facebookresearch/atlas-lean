/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherInfinitesimals

/-!
# Coordinate selection on higher infinitesimal tuples

A function `Fin m → Fin n` induces a map `Dₖ(n) ⟶ Dₖ(m)` at fixed order. The equations
for the target follow by composing their index words with the label function, so injectivity
is not required. Identity and composition follow from the selected coordinates.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe v u

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] (k : ℕ) {n m l : ℕ}
  [HasProduct (fun _ : Fin n ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R)] [HasTupleEqualizer[R,k,n]]

section Target

variable [HasProduct (fun _ : Fin m ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin m ↦ R)] [HasTupleEqualizer[R,k,m]]

/-- Select the source coordinate `f j` at each target label `j`, allowing repeated labels. -/
def select (f : Fin m → Fin n) :
    higherInfinitesimalsTuple R k n ⟶ higherInfinitesimalsTuple R k m :=
  lift R k m (fun j ↦ coord R k n (f j)) (fun word ↦ by
    simpa only [Category.id_comp, Function.comp_apply] using
      prod_coord R k n (𝟙 (higherInfinitesimalsTuple R k n)) (f ∘ word))

/-- Pulling back a coordinate along selection reads the corresponding source coordinate. -/
@[reassoc (attr := simp)]
theorem select_coord (f : Fin m → Fin n) (j : Fin m) :
    select R k f ≫ coord R k m j = coord R k n (f j) :=
  lift_coord R k m _ _ j

/-- Selection composes contravariantly in the label functions. -/
@[reassoc]
theorem select_comp [HasProduct (fun _ : Fin l ↦ R)]
    [HasProduct (fun _ : Fin (k + 1) → Fin l ↦ R)] [HasTupleEqualizer[R,k,l]]
    (f : Fin m → Fin n) (g : Fin l → Fin m) :
    select R k f ≫ select R k g = select R k (f ∘ g) :=
  hom_ext R k l (fun j ↦ by simp only [Category.assoc, select_coord, Function.comp_apply])

end Target

/-- Selecting each coordinate by its own label is the identity. -/
@[simp]
theorem select_id : select R k (id : Fin n → Fin n) = 𝟙 (higherInfinitesimalsTuple R k n) :=
  hom_ext R k n (fun j ↦ by simp only [select_coord, id_eq, Category.id_comp])

end CategoryTheory.higherInfinitesimalsTuple
