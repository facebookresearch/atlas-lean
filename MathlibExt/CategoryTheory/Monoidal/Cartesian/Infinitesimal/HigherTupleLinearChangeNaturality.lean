/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleLinearChange
public import Mathlib.Data.Matrix.Basic

/-!
# Parameter restriction of higher tuple coordinate changes

Pulling a matrix unit back entrywise along a parameter morphism commutes with the
coordinate change on the product with the higher tuple locus. The same holds for the
inverse coordinate change. Each resulting square is a pullback, since its horizontal
maps are isomorphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (fst snd toUnit)
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] (k n : ℕ)
  [HasProduct (fun _ : Fin n ↦ R)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R)]
  [HasEqualizer (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ C ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))]
  {P S : C}

local notation "D" => higherInfinitesimalsTuple R k n
local notation "M" => Matrix (Fin n) (Fin n) (S ⟶ R)
local notation "pull[" f "," a "]" =>
  Units.map (RingHom.toMonoidHom (RingHom.mapMatrix
    (CommRingCat.Hom.hom (Functor.map (yonedaCommRingObj R) (op f))))) a

private theorem substitutionMap_restrict (f : P ⟶ S) (a : M) :
    linearSubstitutionMap R k P (fun j i ↦ f ≫ a j i) =
      (f ⊗ₘ 𝟙 D) ≫ linearSubstitutionMap R k S (fun j i ↦ a j i) := by
  rw [linearSubstitutionMap, linearSubstitutionMap, comp_linearSubstitution]
  simp only [CartesianMonoidalCategory.tensorHom_fst_assoc,
    CartesianMonoidalCategory.tensorHom_snd, Category.comp_id]

/-- Changing coordinates by the restricted matrix and then changing the parameter
agrees with changing the parameter first and then applying the original matrix. -/
@[reassoc]
theorem linearChangeIso_hom_natural (f : P ⟶ S) (a : Mˣ) :
    (linearChangeIso R k n P pull[f,a]).hom ≫ (f ⊗ₘ 𝟙 D) =
      (f ⊗ₘ 𝟙 D) ≫ (linearChangeIso R k n S a).hom := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
      linearChangeIso_hom_fst_assoc, linearChangeIso_hom_fst]
  · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd, Category.comp_id,
      linearChangeIso_hom_snd]
    exact substitutionMap_restrict R k n f a.val

/-- The same parameter restriction square commutes for the inverse matrix substitutions. -/
@[reassoc]
theorem linearChangeIso_inv_natural (f : P ⟶ S) (a : Mˣ) :
    (linearChangeIso R k n P pull[f,a]).inv ≫ (f ⊗ₘ 𝟙 D) =
      (f ⊗ₘ 𝟙 D) ≫ (linearChangeIso R k n S a).inv := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
      linearChangeIso_inv_fst_assoc, linearChangeIso_inv_fst]
  · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd, Category.comp_id,
      linearChangeIso_inv_snd]
    exact substitutionMap_restrict R k n f a.inv

/-- The parameter restriction square for the forward coordinate change is a pullback.
Its horizontal legs are the actual coordinate change isomorphisms. -/
theorem linearChangeIso_hom_isPullback (f : P ⟶ S) (a : Mˣ) :
    IsPullback (linearChangeIso R k n P pull[f,a]).hom (f ⊗ₘ 𝟙 D)
      (f ⊗ₘ 𝟙 D) (linearChangeIso R k n S a).hom :=
  IsPullback.of_horiz_isIso ⟨linearChangeIso_hom_natural R k n f a⟩

/-- The parameter restriction square for the inverse coordinate change is a pullback. -/
theorem linearChangeIso_inv_isPullback (f : P ⟶ S) (a : Mˣ) :
    IsPullback (linearChangeIso R k n P pull[f,a]).inv (f ⊗ₘ 𝟙 D)
      (f ⊗ₘ 𝟙 D) (linearChangeIso R k n S a).inv :=
  IsPullback.of_horiz_isIso ⟨linearChangeIso_inv_natural R k n f a⟩

end CategoryTheory.higherInfinitesimalsTuple
