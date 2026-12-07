/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductFiber
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductFiber

/-!
# Stage restriction of joint indexed higher-tuple fibers

Precomposition restricts both the tuple and its prescribed target. The native
product and carrier comparisons commute with this operation in both directions.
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
  {I : Type w} {J : Type w'} {T U : C} {P Q : CommRingObjCat C}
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

/-- Restrict the joint fiber by precomposition, with the prescribed target moved
along the same stage map. No projection is discarded when an index is omitted. -/
def selectedFactorJointFiberPrecomp (g : U ⟶ T) (y : T ⟶ ∏ᶜ B) (y' : U ⟶ ∏ᶜ B)
    (hy : g ≫ y = y') (i : I) (x : selectedFactorJointFiber choose r k n y i) :
    selectedFactorJointFiber choose r k n y' i := by
  refine ⟨g ≫ x.val, ?_⟩
  rintro ⟨j, hj⟩
  subst i
  simpa only [← hy, cast_eq, Category.assoc] using
    congrArg (fun h : T ⟶ B j ↦ g ≫ h) (x.property ⟨j, rfl⟩)

variable [HasProduct Loci[R,k,n]]

local notation "selected" => Pi.map' (f := A) (g := B) choose (fun j ↦ map k n (r j))

/-- Projecting to each joint factor fiber commutes with restriction of stages. -/
theorem selectedFactorProductFiberEquiv_precomp (g : U ⟶ T) (y : T ⟶ ∏ᶜ B)
    (x : {x : T ⟶ ∏ᶜ A // x ≫ selected = y}) :
    selectedFactorProductFiberEquiv choose r k n (g ≫ y)
        ⟨g ≫ x.val, by rw [Category.assoc, x.property]⟩ =
      fun i ↦ selectedFactorJointFiberPrecomp choose r k n g y (g ≫ y) rfl i
        (selectedFactorProductFiberEquiv choose r k n y x i) := by
  funext i
  apply Subtype.ext
  change (g ≫ x.val) ≫ Pi.π A i = g ≫ (x.val ≫ Pi.π A i)
  exact Category.assoc _ _ _

/-- Assembling the full family by the native product lift commutes with restriction. -/
theorem selectedFactorProductFiberEquiv_symm_precomp (g : U ⟶ T) (y : T ⟶ ∏ᶜ B)
    (x : ∀ i, selectedFactorJointFiber choose r k n y i) :
    ((selectedFactorProductFiberEquiv choose r k n (g ≫ y)).symm
      (fun i ↦ selectedFactorJointFiberPrecomp choose r k n g y (g ≫ y) rfl i (x i))).val =
      g ≫ ((selectedFactorProductFiberEquiv choose r k n y).symm x).val := by
  change Pi.lift (fun i ↦ g ≫ (x i).val) = g ≫ Pi.lift (fun i ↦ (x i).val)
  apply Pi.hom_ext
  intro i
  simp only [Pi.lift_comp_π, Category.assoc]

variable (p : ∀ i, P ⟶ R i) (q : ∀ j, Q ⟶ S j)
  (hp : IsLimit (Fan.mk P.X (fun i ↦ (p i).hom)))
  (hq : IsLimit (Fan.mk Q.X (fun j ↦ (q j).hom)))
  [HasProduct (fun _ : Fin n ↦ P.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ P.X)] [HasTupleEqualizer[P.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ Q.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ Q.X)] [HasTupleEqualizer[Q.X,k,n]]

local notation "carrierMap" =>
  map k n (indexedRingFactorMap id (fun j ↦ p (choose j) ≫ r j) q hq)
local notation "targetHom" => Iso.hom (indexedProductRingIso k n q hq)

/-- The carrier comparison restricts to the joint family over the moved target.
The equality of its two prescribed targets is just associativity of composition. -/
theorem selectedCarrierTupleFiberEquiv_precomp (g : U ⟶ T)
    (y : T ⟶ higherInfinitesimalsTuple Q.X k n)
    (x : {x : T ⟶ higherInfinitesimalsTuple P.X k n // x ≫ carrierMap = y}) :
    selectedCarrierTupleFiberEquiv choose r k n p q hp hq (g ≫ y)
        ⟨g ≫ x.val, by rw [Category.assoc, x.property]⟩ =
      fun i ↦ selectedFactorJointFiberPrecomp choose r k n g (y ≫ targetHom)
        ((g ≫ y) ≫ targetHom) (Category.assoc _ _ _).symm i
        (selectedCarrierTupleFiberEquiv choose r k n p q hp hq y x i) := by
  funext i
  apply Subtype.ext
  simp only [selectedCarrierTupleFiberEquiv_apply, selectedFactorJointFiberPrecomp, Category.assoc]

/-- Assembling the restricted family gives the restriction of the assembled carrier tuple. -/
theorem selectedCarrierTupleFiberEquiv_symm_precomp (g : U ⟶ T)
    (y : T ⟶ higherInfinitesimalsTuple Q.X k n)
    (x : ∀ i, selectedFactorJointFiber choose r k n (y ≫ targetHom) i) :
    ((selectedCarrierTupleFiberEquiv choose r k n p q hp hq (g ≫ y)).symm
      (fun i ↦ selectedFactorJointFiberPrecomp choose r k n g (y ≫ targetHom)
        ((g ≫ y) ≫ targetHom) (Category.assoc _ _ _).symm i (x i))).val =
      g ≫ ((selectedCarrierTupleFiberEquiv choose r k n p q hp hq y).symm x).val := by
  simp only [selectedCarrierTupleFiberEquiv_symm_apply, selectedFactorJointFiberPrecomp]
  have h : Pi.lift (fun i ↦ g ≫ (x i).val) = g ≫ Pi.lift (fun i ↦ (x i).val) := by
    apply Pi.hom_ext
    intro i
    simp only [Pi.lift_comp_π, Category.assoc]
  rw [h, Category.assoc]

end CategoryTheory.higherInfinitesimalsTuple
