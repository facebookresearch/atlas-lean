/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductRing

/-! # Naturality of the indexed product comparison for higher tuples -/

@[expose] public section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe v u w

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

local notation "Loci[" F "," k "," n "]" =>
  (fun a ↦ higherInfinitesimalsTuple (CommRingObjCat.X (F a)) k n)

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {ι : Type w} (k n : ℕ) {P Q : CommRingObjCat C} {R S : ι → CommRingObjCat C}
  [∀ a, HasProduct (fun _ : Fin n ↦ (R a).X)]
  [∀ a, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R a).X)]
  [∀ a, HasTupleEqualizer[(R a).X,k,n]] [HasProduct Loci[R,k,n]]
  [∀ a, HasProduct (fun _ : Fin n ↦ (S a).X)]
  [∀ a, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (S a).X)]
  [∀ a, HasTupleEqualizer[(S a).X,k,n]] [HasProduct Loci[S,k,n]]
  [HasProduct (fun _ : Fin n ↦ P.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ P.X)] [HasTupleEqualizer[P.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ Q.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ Q.X)] [HasTupleEqualizer[Q.X,k,n]]

/-- For two supplied product rings, a ring morphism compatible with the factor maps
induces the same higher tuple map as the indexed product of their induced maps, under
the native product comparisons. -/
@[reassoc]
theorem indexedProductRingIso_naturality (p : ∀ a, P ⟶ R a)
    (hp : IsLimit (Fan.mk P.X (fun a ↦ (p a).hom))) (q : ∀ a, Q ⟶ S a)
    (hq : IsLimit (Fan.mk Q.X (fun a ↦ (q a).hom))) (g : P ⟶ Q) (f : ∀ a, R a ⟶ S a)
    (h : ∀ a, g ≫ q a = p a ≫ f a) :
    map k n g ≫ (indexedProductRingIso k n q hq).hom =
      (indexedProductRingIso k n p hp).hom ≫ Limits.Pi.map (fun a ↦ map k n (f a)) := by
  apply Pi.hom_ext
  intro a
  simp only [Category.assoc, Pi.map_π, indexedProductRingIso_hom_π,
    indexedProductRingIso_hom_π_assoc]
  rw [← map_comp, ← map_comp, h]

end CategoryTheory.higherInfinitesimalsTuple
