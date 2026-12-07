/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductFiber

/-!
# Changing the rings in a joint fiber of higher tuples

A commuting square at each selected occurrence transports the full joint fiber, using
all its observations at repeated labels and keeping the choices at omitted labels.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped RingObj CommRingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u v w w'

local notation "HasTuple[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

local notation "Loci[" F "," k "," n "]" =>
  (fun i ↦ higherInfinitesimalsTuple (CommRingObjCat.X (F i)) k n)

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {J : Type w'} {T : C} {P Q P' Q' : CommRingObjCat C}
  {R R' : I → CommRingObjCat C} {S S' : J → CommRingObjCat C}
  (choose : J → I) (r : ∀ j, R (choose j) ⟶ S j) (r' : ∀ j, R' (choose j) ⟶ S' j)
  (a : ∀ i, R i ⟶ R' i) (b : ∀ j, S j ⟶ S' j)
  (sq : ∀ j, r j ≫ b j = a (choose j) ≫ r' j) (k n : ℕ)
  [∀ i, HasProduct (fun _ : Fin n ↦ (R i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R i).X)] [∀ i, HasTuple[(R i).X,k,n]]
  [∀ i, HasProduct (fun _ : Fin n ↦ (R' i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R' i).X)] [∀ i, HasTuple[(R' i).X,k,n]]
  [∀ j, HasProduct (fun _ : Fin n ↦ (S j).X)]
  [∀ j, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (S j).X)] [∀ j, HasTuple[(S j).X,k,n]]
  [∀ j, HasProduct (fun _ : Fin n ↦ (S' j).X)]
  [∀ j, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (S' j).X)] [∀ j, HasTuple[(S' j).X,k,n]]
  [HasProduct Loci[S,k,n]] [HasProduct Loci[S',k,n]]
  (q : ∀ j, Q ⟶ S j) (q' : ∀ j, Q' ⟶ S' j)
  (hq : IsLimit (Fan.mk Q.X (fun j ↦ (q j).hom)))
  (hq' : IsLimit (Fan.mk Q'.X (fun j ↦ (q' j).hom)))
  [HasProduct (fun _ : Fin n ↦ Q.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ Q.X)] [HasTuple[Q.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ Q'.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ Q'.X)] [HasTuple[Q'.X,k,n]]

local notation "B" => indexedRingFactorMap id (fun j ↦ q j ≫ b j) q' hq'
local notation "Qiso" => Iso.hom (indexedProductRingIso k n q hq)
local notation "Qiso'" => Iso.hom (indexedProductRingIso k n q' hq')
local notation "L[" X "]" => higherInfinitesimalsTuple (CommRingObjCat.X X) k n

/-- Move a joint choice by the source factor map and move its prescribed target by the
native carrier lift. Every observation of a repeated label is transported by its own square. -/
def selectedCarrierJointChoiceMap (y : T ⟶ L[Q]) (i : I)
    (x : selectedFactorJointFiber choose r k n (y ≫ Qiso) i) :
    selectedFactorJointFiber choose r' k n ((y ≫ map k n B) ≫ Qiso') i := by
  refine ⟨x.val ≫ map k n (a i), ?_⟩
  rintro ⟨j, hj⟩
  subst i
  have obs : x.val ≫ map k n (r j) = y ≫ map k n (q j) := by
    simpa only [cast_eq, Category.assoc, indexedProductRingIso_hom_π] using
      x.property ⟨j, rfl⟩
  simp only [cast_eq, Category.assoc, indexedProductRingIso_hom_π, ← map_comp,
    indexedRingFactorMap_comp, id_eq, ← sq j]
  rw [map_comp, map_comp, ← Category.assoc, obs, Category.assoc]

variable (p : ∀ i, P ⟶ R i) (p' : ∀ i, P' ⟶ R' i)
  (hp' : IsLimit (Fan.mk P'.X (fun i ↦ (p' i).hom)))
  [HasProduct (fun _ : Fin n ↦ P.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ P.X)] [HasTuple[P.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ P'.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ P'.X)] [HasTuple[P'.X,k,n]]

local notation "F" => indexedRingFactorMap id (fun j ↦ p (choose j) ≫ r j) q hq
local notation "F'" => indexedRingFactorMap id (fun j ↦ p' (choose j) ≫ r' j) q' hq'
local notation "A" => indexedRingFactorMap id (fun i ↦ p i ≫ a i) p' hp'

include sq in
private theorem carrierSquare : F ≫ B = A ≫ F' := by
  apply CommRingObjCat.hom_ext
  apply Fan.IsLimit.hom_ext hq'
  intro j
  have e : (F ≫ B) ≫ q' j = (A ≫ F') ≫ q' j := by
    simp only [Category.assoc, indexedRingFactorMap_comp, indexedRingFactorMap_comp_assoc,
      id_eq, sq j]
  exact congrArg (fun g ↦ g.hom) e

/-- The native carrier lift sends a fiber point over `y` to a fiber point over the
actual image of `y` under the target lift. Only the supplied product fans are used. -/
def selectedCarrierTupleFiberMap (y : T ⟶ L[Q])
    (x : {x : T ⟶ L[P] // x ≫ map k n F = y}) :
    {x' : T ⟶ L[P'] // x' ≫ map k n F' = y ≫ map k n B} := by
  refine ⟨x.val ≫ map k n A, ?_⟩
  rw [Category.assoc, ← map_comp, ← carrierSquare choose r r' a b sq q q' hq hq' p p' hp',
    map_comp, ← Category.assoc, x.property]

variable [HasProduct Loci[R,k,n]] [HasProduct Loci[R',k,n]]
  (hp : IsLimit (Fan.mk P.X (fun i ↦ (p i).hom)))

/-- The joint-fiber equivalence intertwines the actual carrier lift with transport of
all factor choices, including the choices at source labels that are never selected. -/
theorem selectedCarrierTupleFiberEquiv_factorMap (y : T ⟶ L[Q])
    (x : {x : T ⟶ L[P] // x ≫ map k n F = y}) :
    selectedCarrierTupleFiberEquiv choose r' k n p' q' hp' hq' (y ≫ map k n B)
        (selectedCarrierTupleFiberMap choose r r' a b sq k n q q' hq hq' p p' hp' y x) =
      fun i ↦ selectedCarrierJointChoiceMap choose r r' a b sq k n q q' hq hq' y i
        (selectedCarrierTupleFiberEquiv choose r k n p q hp hq y x i) := by
  funext i
  apply Subtype.ext
  simp only [selectedCarrierTupleFiberEquiv_apply, selectedCarrierTupleFiberMap,
    selectedCarrierJointChoiceMap, Category.assoc, ← map_comp, indexedRingFactorMap_comp, id_eq]

end CategoryTheory.higherInfinitesimalsTuple
