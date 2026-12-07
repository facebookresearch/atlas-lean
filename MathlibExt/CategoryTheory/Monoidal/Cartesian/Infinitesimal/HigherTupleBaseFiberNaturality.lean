/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleBaseFiber

/-!
# Restriction of wide-pullback base fibers of higher tuples

Precomposing a generalized point moves its base tuple by the same stage map. The
native factor-fiber equivalence and its inverse commute with this restriction. The
inverse retains the moved base even when the family of factors is empty.
-/

public noncomputable section

namespace CategoryTheory.higherInfinitesimalsTuple

open Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

universe u v w

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} (k n : ℕ) {P A : CommRingObjCat C} {R : I → CommRingObjCat C}
  (f : ∀ i, R i ⟶ A) (b : P ⟶ A) (p : ∀ i, P ⟶ R i)
  (hw : ∀ i, (p i).hom ≫ (f i).hom = b.hom)
  [HasProduct (fun _ : Fin n ↦ A.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ A.X)]
  [HasTupleEqualizer[A.X,k,n]]
  [∀ i, HasProduct (fun _ : Fin n ↦ (R i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R i).X)]
  [∀ i, HasTupleEqualizer[(R i).X,k,n]]
  [HasProduct (fun _ : Fin n ↦ P.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ P.X)]
  [HasTupleEqualizer[P.X,k,n]]

local notation "L[" X "]" => higherInfinitesimalsTuple X k n

variable (h : IsLimit (WidePullbackCone.mk b.hom (fun i ↦ (p i).hom) hw))
  (s : WidePullbackCone (fun i ↦ map k n (f i))) (hs : IsLimit s)
  {T U : C}

/-- Restricting a point over `a` and then projecting to the factor fibers over `g ≫ a`
agrees with restricting the original projections. -/
theorem widePullbackRingBaseFiberEquiv_precomp (a : T ⟶ L[A.X]) (g : U ⟶ T)
    (z : {z : T ⟶ L[P.X] // z ≫ map k n b = a}) :
    widePullbackRingBaseFiberEquiv k n f b p hw h s hs (g ≫ a)
      ⟨g ≫ z.val, by rw [Category.assoc, z.property]⟩ =
    fun i ↦ ⟨g ≫ (widePullbackRingBaseFiberEquiv k n f b p hw h s hs a z i).val,
      by
        rw [Category.assoc,
          (widePullbackRingBaseFiberEquiv k n f b p hw h s hs a z i).property]⟩ := by
  funext i
  apply Subtype.ext
  simp only [widePullbackRingBaseFiberEquiv_apply, Category.assoc]

/-- The native inverse lifts the restricted factors over `g ≫ a` to the restriction of
the original lift. No factor is needed to recover the moved base. -/
theorem widePullbackRingBaseFiberEquiv_symm_precomp (a : T ⟶ L[A.X]) (g : U ⟶ T)
    (x : ∀ i, {x : T ⟶ L[(R i).X] // x ≫ map k n (f i) = a}) :
    (widePullbackRingBaseFiberEquiv k n f b p hw h s hs (g ≫ a)).symm
      (fun i ↦ ⟨g ≫ (x i).val, by rw [Category.assoc, (x i).property]⟩) =
    ⟨g ≫ ((widePullbackRingBaseFiberEquiv k n f b p hw h s hs a).symm x).val,
      by
        rw [Category.assoc,
          ((widePullbackRingBaseFiberEquiv k n f b p hw h s hs a).symm x).property]⟩ := by
  apply Subtype.ext
  simp only [widePullbackRingBaseFiberEquiv_symm_val]
  rw [← Category.assoc g]
  congr 1
  apply WidePullbackCone.IsLimit.hom_ext hs
  · simp only [Category.assoc, WidePullbackCone.IsLimit.lift_base]
  · intro i
    simp only [Category.assoc, WidePullbackCone.IsLimit.lift_π]

end CategoryTheory.higherInfinitesimalsTuple
