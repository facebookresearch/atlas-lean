/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductReindex

/-!
# Selected factor morphisms of indexed products of higher tuples

For each target label, choose a source factor and a ring morphism from that factor.
The carrier product lift of the resulting composites agrees on higher tuples with
the dependent product map of the selected factor morphisms.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe v u w w'

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

local notation "Loci[" F "," k "," n "]" =>
  (fun i ↦ higherInfinitesimalsTuple (CommRingObjCat.X (F i)) k n)

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {J : Type w'} {P Q : CommRingObjCat C}
  {R : I → CommRingObjCat C} {S : J → CommRingObjCat C} (choose : J → I)
  (p : ∀ i, P ⟶ R i) (q : ∀ j, Q ⟶ S j)
  (hq : IsLimit (Fan.mk Q.X (fun j ↦ (q j).hom))) (r : ∀ j, R (choose j) ⟶ S j)
  (k n : ℕ)
  [∀ i, HasProduct (fun _ : Fin n ↦ (R i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R i).X)]
  [∀ i, HasTupleEqualizer[(R i).X,k,n]] [HasProduct Loci[R,k,n]]
  [∀ j, HasProduct (fun _ : Fin n ↦ (S j).X)]
  [∀ j, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (S j).X)]
  [∀ j, HasTupleEqualizer[(S j).X,k,n]] [HasProduct Loci[S,k,n]]
  [HasProduct (fun _ : Fin n ↦ P.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ P.X)] [HasTupleEqualizer[P.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ Q.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ Q.X)] [HasTupleEqualizer[Q.X,k,n]]

/-- The native higher-tuple comparison sends the ring lift of the legs `p (choose j) ≫ r j`
to `Pi.map'` of the corresponding factor tuple maps. The ring lift uses the identity selector
on the already assembled target-indexed family of legs. -/
@[reassoc]
theorem indexedProductRingIso_selectedFactorMap
    (hp : IsLimit (Fan.mk P.X (fun i ↦ (p i).hom))) :
    map k n (indexedRingFactorMap id (fun j ↦ p (choose j) ≫ r j) q hq) ≫
        (indexedProductRingIso k n q hq).hom =
      (indexedProductRingIso k n p hp).hom ≫ Pi.map' choose (fun j ↦ map k n (r j)) := by
  apply Pi.hom_ext
  intro j
  simp only [Category.assoc, indexedProductRingIso_hom_π, Pi.map'_comp_π,
    indexedProductRingIso_hom_π_assoc, ← map_comp, indexedRingFactorMap_comp, id_eq]

end CategoryTheory.higherInfinitesimalsTuple
