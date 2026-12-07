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
# Sections of selected factor maps of higher tuples

A section must lift all observations at each used source label jointly. Conversely,
sections of the joint observation maps give an actual section by the original fiber
comparison, with the all-zero tuple at each unused label.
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

/-- Read all selected observations at a fixed source label, with their original positions. -/
@[expose]
def indexedTupleJointMap (i : I) [HasProduct (fun j : {j : J // choose j = i} ↦ B j.val)] :
    A i ⟶ ∏ᶜ Obs[i] :=
  Pi.lift fun j ↦ eqToHom (congrArg A j.property.symm) ≫ map k n (r j.val)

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
local notation "QTuple" => higherInfinitesimalsTuple Q.X k n
local notation "targetIso" => indexedProductRingIso k n q hq

private def sectionPoints
    (sections : ∀ i, (∃ j, choose j = i) → SplitEpi (indexedTupleJointMap choose r k n i)) :
    ∀ i, selectedFactorJointFiber choose r k n (𝟙 QTuple ≫ Iso.hom targetIso) i := by
  classical
  let observe (i : I) : QTuple ⟶ ∏ᶜ Obs[i] := Pi.lift fun j ↦ map k n (q j.val)
  let obtainPoint (i : I) : QTuple ⟶ A i := if h : ∃ j, choose j = i then
    observe i ≫ (sections i h).section_ else zeroAt k n (R i).X
  intro i
  refine ⟨obtainPoint i, ?_⟩
  rintro ⟨j, hj⟩
  subst i
  have used : ∃ l, choose l = choose j := ⟨j, rfl⟩
  have joint := congrArg (fun m ↦ m ≫ Pi.π Obs[choose j] ⟨j, rfl⟩) (sections (choose j) used).id
  simp only [indexedTupleJointMap, Category.assoc, Pi.lift_comp_π, eqToHom_refl,
    Category.id_comp] at joint
  change cast (congrArg (fun i ↦ QTuple ⟶ A i) (Eq.refl (choose j))) (obtainPoint (choose j)) ≫
      map k n (r j) = (𝟙 QTuple ≫ (targetIso).hom) ≫ Pi.π B j
  rw [cast_eq, Category.id_comp, indexedProductRingIso_hom_π]
  unfold obtainPoint
  rw [dite_eq_left used, Category.assoc, joint]
  exact Pi.lift_comp_π (fun l : Occ[choose j] ↦ map k n (q l.val)) ⟨j, rfl⟩

/-- Assemble chosen joint sections into a section of the original carrier-induced tuple map. -/
def indexedTupleFactorSection
    (sections : ∀ i, (∃ j, choose j = i) → SplitEpi (indexedTupleJointMap choose r k n i)) :
    SplitEpi carrierMap := by
  let y : QTuple ⟶ QTuple := 𝟙 _
  have xs : ∀ i, selectedFactorJointFiber choose r k n (y ≫ (targetIso).hom) i :=
    sectionPoints choose r k n q hq sections
  let x := (selectedCarrierTupleFiberEquiv choose r k n p q hp hq y).symm xs
  exact ⟨x.val, x.property⟩

include hp in
/-- The carrier-induced tuple map splits precisely when the observations at each used
source label have a simultaneous section. Splitting the individual maps is not required
or used in place of a joint section. -/
theorem isSplitEpi_indexedTupleFactorMap_iff : IsSplitEpi carrierMap ↔
    ∀ i, (∃ j, choose j = i) → IsSplitEpi (indexedTupleJointMap choose r k n i) := by
  classical
  constructor
  · rintro ⟨⟨sectionData⟩⟩ i _
    let x : { z // z ≫ carrierMap = 𝟙 QTuple } := ⟨sectionData.section_, sectionData.id⟩
    let infos := selectedCarrierTupleFiberEquiv choose r k n p q hp hq (𝟙 QTuple) x
    let pad (j : J) : (∏ᶜ Obs[i]) ⟶ B j :=
      if h : choose j = i then Pi.π Obs[i] ⟨j, h⟩ else zeroAt k n (S j).X
    let extend := Pi.lift pad ≫ (targetIso).inv
    refine IsSplitEpi.mk' ⟨extend ≫ (infos i).val, ?_⟩
    apply Pi.hom_ext
    rintro ⟨j, hj⟩
    subst i
    have hobs := (infos (choose j)).property ⟨j, rfl⟩
    simp only [cast_eq, Category.id_comp] at hobs
    simp only [indexedTupleJointMap, Category.assoc, Pi.lift_comp_π, eqToHom_refl,
      Category.id_comp, hobs]
    change (Pi.lift pad ≫ (targetIso).inv) ≫ (targetIso).hom ≫ Pi.π B j = _
    rw [Category.assoc, Iso.inv_hom_id_assoc, Pi.lift_comp_π]
    exact dite_eq_left rfl
  · intro h
    exact IsSplitEpi.mk' (indexedTupleFactorSection choose r k n p q hp hq
      (fun i hi ↦ (h i hi).exists_splitEpi.some))

end CategoryTheory.higherInfinitesimalsTuple
