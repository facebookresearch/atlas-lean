/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackRing

/-! # Coordinate selection in a wide pullback of higher infinitesimal tuples -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u v w

local notation "Words[" X "," k "," n "]" =>
  HasProduct (fun _ : Fin (k + 1) → Fin n ↦ X)
local notation "TupleEq[" X "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap X (Int.castRingHom (𝟙_ _ ⟶ X)) (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ X) ≫ PolynomialLocus.zeroPoint X (Fin (k + 1) → Fin n))

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} (k n m : ℕ) {P A : CommRingObjCat C} {R : I → CommRingObjCat C}
  (f : ∀ i, R i ⟶ A) (b : P ⟶ A) (p : ∀ i, P ⟶ R i)
  (hw : ∀ i, (p i).hom ≫ (f i).hom = b.hom)
  (h : IsLimit (WidePullbackCone.mk b.hom (fun i ↦ (p i).hom) hw))
  [HasProduct (fun _ : Fin n ↦ A.X)] [Words[A.X,k,n]] [TupleEq[A.X,k,n]]
  [HasProduct (fun _ : Fin m ↦ A.X)] [Words[A.X,k,m]] [TupleEq[A.X,k,m]]
  [∀ i, HasProduct (fun _ : Fin n ↦ (R i).X)]
  [∀ i, Words[(R i).X,k,n]] [∀ i, TupleEq[(R i).X,k,n]]
  [∀ i, HasProduct (fun _ : Fin m ↦ (R i).X)]
  [∀ i, Words[(R i).X,k,m]] [∀ i, TupleEq[(R i).X,k,m]]
  [HasProduct (fun _ : Fin n ↦ P.X)] [Words[P.X,k,n]] [TupleEq[P.X,k,n]]
  [HasProduct (fun _ : Fin m ↦ P.X)] [Words[P.X,k,m]] [TupleEq[P.X,k,m]]

/-- Selecting coordinates in the carrier tuple agrees with the wide pullback lift of the
base and factor selections. The base projection participates even for an empty family. -/
theorem widePullbackRingIso_select (s : WidePullbackCone (fun i ↦ map k n (f i)))
    (hs : IsLimit s) (t : WidePullbackCone (fun i ↦ map k m (f i))) (ht : IsLimit t)
    (labels : Fin m → Fin n) :
    select P.X k labels ≫ (widePullbackRingIso k m f b p hw h t ht).hom =
      (widePullbackRingIso k n f b p hw h s hs).hom ≫
        WidePullbackCone.IsLimit.lift ht (s.base ≫ select A.X k labels)
          (fun i ↦ s.π i ≫ select (R i).X k labels) (fun i ↦ by
            rw [Category.assoc, ← map_select, ← Category.assoc, s.condition]) := by
  apply WidePullbackCone.IsLimit.hom_ext ht
  · simp only [Category.assoc, widePullbackRingIso_hom_base, WidePullbackCone.IsLimit.lift_base]
    rw [← Category.assoc, widePullbackRingIso_hom_base, map_select]
  · intro i
    simp only [Category.assoc, widePullbackRingIso_hom_π, WidePullbackCone.IsLimit.lift_π]
    rw [← Category.assoc, widePullbackRingIso_hom_π, map_select]

end CategoryTheory.higherInfinitesimalsTuple
