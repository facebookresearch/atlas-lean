/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductSection

/-!
# Retractions of selected factor maps of higher tuples

A retraction recovers each source tuple from all its observations together.
Unlike for sections, recovery at each unused label must also factor through its
empty observation product.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped RingObj CommRingObj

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
  {R : I → CommRingObjCat C} {S : J → CommRingObjCat C}
  (choose : J → I) (r : ∀ j, R (choose j) ⟶ S j) (k n : ℕ)
  [∀ i, HasProduct (fun _ : Fin n ↦ (R i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R i).X)]
  [∀ i, HasTupleEqualizer[(R i).X,k,n]]
  [∀ j, HasProduct (fun _ : Fin n ↦ (S j).X)]
  [∀ j, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (S j).X)]
  [∀ j, HasTupleEqualizer[(S j).X,k,n]]

local notation "A" => Loci[R,k,n]
local notation "B" => Loci[S,k,n]
local notation "Occ[" i "]" => {j : J // choose j = i}
local notation "Obs[" i "]" => (fun j : Occ[i] ↦ B (Subtype.val j))

private def zeroAt {U : C} (R₀ : C) [CommRingObj R₀]
    [HasProduct (fun _ : Fin n ↦ R₀)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R₀)]
    [HasTupleEqualizer[R₀,k,n]] : U ⟶ higherInfinitesimalsTuple R₀ k n :=
  lift R₀ k n (fun _ ↦ 0) fun _ ↦ Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (k + 1))) rfl

variable [HasProduct Loci[R,k,n]] [HasProduct Loci[S,k,n]]
  [∀ i : I, HasProduct (fun j : {j : J // choose j = i} ↦
    higherInfinitesimalsTuple (S j.val).X k n)]
  (p : ∀ i, P ⟶ R i) (q : ∀ j, Q ⟶ S j)
  (hp : IsLimit (Fan.mk P.X (fun i ↦ (p i).hom)))
  (hq : IsLimit (Fan.mk Q.X (fun j ↦ (q j).hom)))
  [HasProduct (fun _ : Fin n ↦ P.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ P.X)]
  [HasTupleEqualizer[P.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ Q.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ Q.X)]
  [HasTupleEqualizer[Q.X,k,n]]

local notation "carrierMap" =>
  map k n (indexedRingFactorMap id (fun j ↦ p (choose j) ≫ r j) q hq)
local notation "targetIso" => indexedProductRingIso k n q hq

local notation "sourceIso" => indexedProductRingIso k n p hp
local notation "joint[" i "]" => indexedTupleJointMap choose r k n i
local notation "selected" => Pi.map' (f := A) (g := B) choose (fun j ↦ map k n (r j))

include hp in
/-- The original carrier-induced tuple map has a retraction precisely when each
source label's joint observation map has a retraction, including at unused labels.
At an unused label this requires recovering its tuple from a terminal object. -/
theorem isSplitMono_indexedTupleFactorMap_iff : IsSplitMono carrierMap ↔
    ∀ i, IsSplitMono joint[i] := by
  classical
  let e := sourceIso
  let d := targetIso
  have square : carrierMap ≫ d.hom = e.hom ≫ selected :=
    indexedProductRingIso_selectedFactorMap choose p q hq r k n hp
  constructor
  · rintro ⟨⟨recover⟩⟩ i
    let padSource (l : I) : A i ⟶ A l := if h : i = l then
      eqToHom (congrArg A h) else zeroAt k n (R l).X
    let padTarget (j : J) : (∏ᶜ Obs[i]) ⟶ B j :=
      if hj : choose j = i then Pi.π Obs[i] ⟨j, hj⟩
      else zeroAt k n (R (choose j)).X ≫ map k n (r j)
    let u := Pi.lift padSource
    let v := Pi.lift padTarget
    have comm : joint[i] ≫ v = u ≫ selected := by
      apply Pi.hom_ext
      intro j
      change (joint[i] ≫ Pi.lift padTarget) ≫ Pi.π B j =
        (Pi.lift padSource ≫ selected) ≫ Pi.π B j
      rw [Category.assoc, Pi.lift_comp_π, Category.assoc, Pi.map'_comp_π,
        ← Category.assoc, Pi.lift_comp_π]
      by_cases hj : choose j = i
      · simp only [padTarget, dite_eq_left hj, padSource, dite_eq_left hj.symm,
          indexedTupleJointMap, Pi.lift_comp_π]
      · simp only [padTarget, dite_eq_right hj, padSource, dite_eq_right (Ne.symm hj)]
        have zero_precomp :
            joint[i] ≫ zeroAt k n (R (choose j)).X = zeroAt k n (R (choose j)).X := by
          apply hom_ext (R (choose j)).X k n
          intro c
          simp only [zeroAt, Category.assoc, lift_coord, AddMonObj.comp_zero]
        rw [← Category.assoc, zero_precomp]
    refine IsSplitMono.mk' ⟨v ≫ d.inv ≫ recover.retraction ≫ e.hom ≫ Pi.π A i, ?_⟩
    have retraction : selected ≫ d.inv ≫ recover.retraction ≫ e.hom = 𝟙 (∏ᶜ A) := by
      have h : selected = e.inv ≫ carrierMap ≫ d.hom := by
        rw [square, Iso.inv_hom_id_assoc]
      rw [h]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc carrierMap,
        recover.id, Category.id_comp, Iso.inv_hom_id]
    calc
      _ = (joint[i] ≫ v) ≫ d.inv ≫ recover.retraction ≫ e.hom ≫ Pi.π A i := by
        simp only [Category.assoc]
      _ = u ≫ Pi.π A i := by
        rw [comm]
        have h := congrArg (fun s ↦ u ≫ s ≫ Pi.π A i) retraction
        simpa only [Category.assoc, Category.id_comp] using h
      _ = _ := ?_
    change Pi.lift padSource ≫ Pi.π A i = _
    rw [Pi.lift_comp_π]
    simp only [padSource, dite_eq_left rfl, eqToHom_refl]
  · intro splits
    let localRecover (i : I) := (splits i).exists_splitMono.some
    let observe (i : I) : (∏ᶜ B) ⟶ ∏ᶜ Obs[i] := Pi.lift fun j ↦ Pi.π B j.val
    have ob (i : I) : selected ≫ observe i = Pi.π A i ≫ joint[i] := by
      apply Pi.hom_ext
      rintro ⟨j, hj⟩
      subst i
      simp only [observe, indexedTupleJointMap, Category.assoc, Pi.lift_comp_π,
        Pi.map'_comp_π, eqToHom_refl, Category.id_comp]
    let v : (∏ᶜ B) ⟶ ∏ᶜ A := Pi.lift fun i ↦ observe i ≫ (localRecover i).retraction
    have hv : selected ≫ v = 𝟙 (∏ᶜ A) := by
      apply Pi.hom_ext
      intro i
      simp only [v, Category.assoc, Pi.lift_comp_π, ← Category.assoc selected, ob,
        Category.id_comp]
      exact (congrArg (fun g : A i ⟶ A i ↦ Pi.π A i ≫ g) (localRecover i).id).trans
        (Category.comp_id _)
    refine IsSplitMono.mk' ⟨d.hom ≫ v ≫ e.inv, ?_⟩
    rw [← Category.assoc carrierMap, square, Category.assoc e.hom,
      ← Category.assoc selected, hv, Category.id_comp, Iso.hom_inv_id]

end CategoryTheory.higherInfinitesimalsTuple
