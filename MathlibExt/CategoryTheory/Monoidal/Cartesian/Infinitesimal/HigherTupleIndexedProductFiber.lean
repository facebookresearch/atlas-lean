/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductFactorMaps

/-!
# Fibers of selected factor maps of higher tuples

At a stage `T`, a fiber of a selected map is a product indexed by the source factors.
The component at a source label consists of one tuple at `T` satisfying the conditions
from every target occurrence that selects that label. At an omitted source label the
component is the entire tuple locus at `T`.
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
  {I : Type w} {J : Type w'} {T : C} {P Q : CommRingObjCat C}
  {R : I → CommRingObjCat C} {S : J → CommRingObjCat C}
  (choose : J → I) (r : ∀ j, R (choose j) ⟶ S j) (k n : ℕ)
  [∀ i, HasProduct (fun _ : Fin n ↦ (R i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R i).X)]
  [∀ i, HasTupleEqualizer[(R i).X,k,n]]
  [∀ j, HasProduct (fun _ : Fin n ↦ (S j).X)]
  [∀ j, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (S j).X)]
  [∀ j, HasTupleEqualizer[(S j).X,k,n]] [HasProduct Loci[S,k,n]]

local notation "A" => Loci[R,k,n]
local notation "B" => Loci[S,k,n]

/-- The joint native fiber at a source label, against all occurrences selecting it. -/
abbrev selectedFactorJointFiber (y : T ⟶ ∏ᶜ B) (i : I) :=
  { x : T ⟶ A i // ∀ j : { j : J // choose j = i },
    cast (congrArg (fun l ↦ T ⟶ A l) j.property.symm) x ≫ map k n (r j.val) = y ≫ Pi.π B j.val }

/-- At an omitted label the joint fiber retains every source tuple, with no condition. -/
def selectedFactorJointFiberOmittedEquiv (y : T ⟶ ∏ᶜ B) (i : I) (hi : ∀ j, choose j ≠ i) :
    selectedFactorJointFiber choose r k n y i ≃ (T ⟶ A i) where
  toFun x := x.val
  invFun x := ⟨x, fun j ↦ (hi j.val j.property).elim⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

variable [HasProduct Loci[R,k,n]]

local notation "selected" => Pi.map' (f := A) (g := B) choose (fun j ↦ map k n (r j))

/-- The fiber of the native product map on `T`-points splits by source labels. The
inverse assembles the given points by the product lift, including at omitted labels. -/
def selectedFactorProductFiberEquiv (y : T ⟶ ∏ᶜ B) :
    { x : T ⟶ ∏ᶜ A // x ≫ selected = y } ≃
      ∀ i, selectedFactorJointFiber choose r k n y i where
  toFun x i := ⟨x.val ≫ Pi.π A i, by
    rintro ⟨j, hj⟩
    subst i
    simpa only [cast_eq, Category.assoc, Pi.map'_comp_π] using
      congrArg (fun g : T ⟶ ∏ᶜ B ↦ g ≫ Pi.π B j) x.property⟩
  invFun x := ⟨Pi.lift (fun i ↦ (x i).val), by
    apply Pi.hom_ext
    intro j
    rw [Category.assoc, Pi.map'_comp_π, ← Category.assoc, Pi.lift_comp_π]
    exact (x (choose j)).property ⟨j, rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    apply Pi.hom_ext
    intro i
    exact Pi.lift_comp_π _ i
  right_inv x := by
    funext i
    apply Subtype.ext
    exact Pi.lift_comp_π _ i

variable (p : ∀ i, P ⟶ R i) (q : ∀ j, Q ⟶ S j)
  (hp : IsLimit (Fan.mk P.X (fun i ↦ (p i).hom)))
  (hq : IsLimit (Fan.mk Q.X (fun j ↦ (q j).hom)))
  [HasProduct (fun _ : Fin n ↦ P.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ P.X)] [HasTupleEqualizer[P.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ Q.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ Q.X)] [HasTupleEqualizer[Q.X,k,n]]

local notation "carrierMap" =>
  map k n (indexedRingFactorMap id (fun j ↦ p (choose j) ≫ r j) q hq)
local notation "sourceHom" => Iso.hom (indexedProductRingIso k n p hp)
local notation "sourceInv" => Iso.inv (indexedProductRingIso k n p hp)
local notation "targetHom" => Iso.hom (indexedProductRingIso k n q hq)

private def carrierToProductFiber (y : T ⟶ higherInfinitesimalsTuple Q.X k n) :
    { x : T ⟶ higherInfinitesimalsTuple P.X k n // x ≫ carrierMap = y } ≃
      { x : T ⟶ ∏ᶜ A // x ≫ selected = y ≫ targetHom } := by
  let e : (T ⟶ higherInfinitesimalsTuple P.X k n) ≃ (T ⟶ ∏ᶜ A) :=
    ⟨fun x ↦ x ≫ sourceHom, fun x ↦ x ≫ sourceInv,
      fun x ↦ by
        change (x ≫ sourceHom) ≫ sourceInv = x
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id],
      fun x ↦ by
        change (x ≫ sourceInv) ≫ sourceHom = x
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩
  refine e.subtypeEquiv fun x ↦ ?_
  change (x ≫ carrierMap = y) ↔ ((x ≫ sourceHom) ≫ selected = y ≫ targetHom)
  rw [Category.assoc, ← indexedProductRingIso_selectedFactorMap choose p q hq r k n hp,
    ← Category.assoc]
  exact ⟨congrArg (· ≫ targetHom), fun h ↦ (cancel_mono targetHom).mp h⟩

/-- The fiber of the actual carrier tuple map, identified by the native comparisons
of the supplied source and target fans. -/
def selectedCarrierTupleFiberEquiv (y : T ⟶ higherInfinitesimalsTuple Q.X k n) :
    { x : T ⟶ higherInfinitesimalsTuple P.X k n // x ≫ carrierMap = y } ≃
      ∀ i, selectedFactorJointFiber choose r k n (y ≫ targetHom) i :=
  (carrierToProductFiber choose r k n p q hp hq y).trans
    (selectedFactorProductFiberEquiv choose r k n (y ≫ targetHom))

/-- The forward carrier comparison reads the original projection of the source tuple. -/
theorem selectedCarrierTupleFiberEquiv_apply (y : T ⟶ higherInfinitesimalsTuple Q.X k n)
    (x : { x : T ⟶ higherInfinitesimalsTuple P.X k n // x ≫ carrierMap = y }) (i : I) :
    (selectedCarrierTupleFiberEquiv choose r k n p q hp hq y x i).val =
      x.val ≫ map k n (p i) := by
  change (x.val ≫ sourceHom) ≫ Pi.π A i = _
  rw [Category.assoc, indexedProductRingIso_hom_π]

/-- The inverse carrier comparison uses the actual inverse fan comparison after the
native product lift of the full family of source tuples. -/
theorem selectedCarrierTupleFiberEquiv_symm_apply (y : T ⟶ higherInfinitesimalsTuple Q.X k n)
    (x : ∀ i, selectedFactorJointFiber choose r k n (y ≫ targetHom) i) :
    ((selectedCarrierTupleFiberEquiv choose r k n p q hp hq y).symm x).val =
      Pi.lift (fun i ↦ (x i).val) ≫ sourceInv := by
  unfold selectedCarrierTupleFiberEquiv
  rfl

end CategoryTheory.higherInfinitesimalsTuple
