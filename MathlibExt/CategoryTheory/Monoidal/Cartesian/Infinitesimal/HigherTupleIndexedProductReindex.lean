/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductRing

/-!
# Selecting factors of indexed product rings and their higher tuples

A map of factor indices induces a ring morphism on the supplied carrier products. The native
higher tuple comparison turns this morphism into selection of the corresponding factor loci.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped AddMonObj MonObj CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe v u w w'

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {J : Type w'} {P Q : CommRingObjCat C} {R : I → CommRingObjCat C}
  (u : J → I) (p : ∀ i, P ⟶ R i) (q : ∀ j, Q ⟶ R (u j))
  (hq : IsLimit (Fan.mk Q.X (fun j ↦ (q j).hom)))

/-- The chosen carrier lift of the selected ring projections is itself a ring morphism. -/
def indexedRingFactorMap : P ⟶ Q where
  hom := Fan.IsLimit.lift hq (fun j ↦ (p (u j)).hom)
  isRingHom := by
    let r : P.X ⟶ Q.X := Fan.IsLimit.lift hq (fun j ↦ (p (u j)).hom)
    have hr (j : J) : r ≫ (q j).hom = (p (u j)).hom := Fan.IsLimit.fac hq _ j
    refine { zero_hom := ?_, add_hom := ?_, one_hom := ?_, mul_hom := ?_ }
    · apply Fan.IsLimit.hom_ext hq
      intro j
      change (ζ ≫ r) ≫ (q j).hom = ζ ≫ (q j).hom
      rw [Category.assoc, hr, IsAddMonHom.zero_hom, IsAddMonHom.zero_hom]
    · apply Fan.IsLimit.hom_ext hq
      intro j
      change (σ ≫ r) ≫ (q j).hom = ((r ⊗ₘ r) ≫ σ) ≫ (q j).hom
      rw [Category.assoc, hr, Category.assoc, IsAddMonHom.add_hom,
        IsAddMonHom.add_hom (q j).hom, ← Category.assoc, ← hr j, tensorHom_comp_tensorHom]
    · apply Fan.IsLimit.hom_ext hq
      intro j
      change (η ≫ r) ≫ (q j).hom = η ≫ (q j).hom
      rw [Category.assoc, hr, IsMonHom.one_hom, IsMonHom.one_hom]
    · apply Fan.IsLimit.hom_ext hq
      intro j
      change (μ ≫ r) ≫ (q j).hom = ((r ⊗ₘ r) ≫ μ) ≫ (q j).hom
      rw [Category.assoc, hr, Category.assoc, IsMonHom.mul_hom,
        IsMonHom.mul_hom (q j).hom, ← Category.assoc, ← hr j, tensorHom_comp_tensorHom]

/-- The composite with a target ring projection is the original selected projection. -/
@[reassoc (attr := simp)]
theorem indexedRingFactorMap_comp (j : J) : indexedRingFactorMap u p q hq ≫ q j = p (u j) :=
  CommRingObjCat.hom_ext (Fan.IsLimit.fac hq _ j)

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

local notation "Loci[" F "," k "," n "]" =>
  (fun i ↦ higherInfinitesimalsTuple (CommRingObjCat.X (F i)) k n)

variable (k n : ℕ)
  [∀ i, HasProduct (fun _ : Fin n ↦ (R i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R i).X)]
  [∀ i, HasTupleEqualizer[(R i).X,k,n]]
  [HasProduct Loci[R,k,n]] [HasProduct Loci[(fun j : J ↦ R (u j)),k,n]]
  [HasProduct (fun _ : Fin n ↦ P.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ P.X)] [HasTupleEqualizer[P.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ Q.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ Q.X)] [HasTupleEqualizer[Q.X,k,n]]

/-- The higher tuple comparison carries reindexing of the supplied ring products to the
native dependent product map on the factor loci, allowing repetitions and omissions. -/
@[reassoc]
theorem indexedProductRingIso_reindex (hp : IsLimit (Fan.mk P.X (fun i ↦ (p i).hom))) :
    map k n (indexedRingFactorMap u p q hq) ≫
        (indexedProductRingIso (R := fun j : J ↦ R (u j)) k n q hq).hom =
      (indexedProductRingIso k n p hp).hom ≫ Pi.map' u (fun _ ↦ 𝟙 _) := by
  apply Pi.hom_ext
  intro j
  simp only [Category.assoc, indexedProductRingIso_hom_π, Pi.map'_comp_π,
    Category.comp_id]
  rw [← map_comp, indexedRingFactorMap_comp]

end CategoryTheory.higherInfinitesimalsTuple
