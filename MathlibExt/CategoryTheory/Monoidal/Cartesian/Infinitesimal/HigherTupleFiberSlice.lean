/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiberStage
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiberStage

/-!
# Representing joint tuple choices over a target point

On the slice over the parameter object of a fixed target point, take the joint choices
for the target moved to each stage. This presheaf is represented by the pullback of
the carrier tuple comparison along the target point.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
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
  {I : Type w} {J : Type w'} {A : C} {P Q : CommRingObjCat C}
  {R : I → CommRingObjCat C} {S : J → CommRingObjCat C}
  (choose : J → I) (r : ∀ j, R (choose j) ⟶ S j) (k n : ℕ)
  [∀ i, HasProduct (fun _ : Fin n ↦ (R i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R i).X)]
  [∀ i, HasTuple[(R i).X,k,n]]
  [∀ j, HasProduct (fun _ : Fin n ↦ (S j).X)]
  [∀ j, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (S j).X)]
  [∀ j, HasTuple[(S j).X,k,n]] [HasProduct Loci[S,k,n]]
  (q : ∀ j, Q ⟶ S j) (hq : IsLimit (Fan.mk Q.X (fun j ↦ (q j).hom)))
  [HasProduct (fun _ : Fin n ↦ Q.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ Q.X)] [HasTuple[Q.X,k,n]]
  (y : A ⟶ higherInfinitesimalsTuple Q.X k n)

local notation "targetAt[" U "]" => (Over.hom U ≫ y) ≫ Iso.hom (indexedProductRingIso k n q hq)

/-- At an object `h : T ⟶ A` of the slice, take the original family of joint choices
for the moved target `h ≫ y`. Restriction precomposes every choice by the slice arrow. -/
def selectedCarrierJointChoices : (Over A)ᵒᵖ ⥤ Type (max v w) where
  obj U := ∀ i, selectedFactorJointFiber choose r k n targetAt[U.unop] i
  map {U V} f := TypeCat.ofHom fun x i ↦
    selectedFactorJointFiberPrecomp choose r k n f.unop.left targetAt[U.unop]
      targetAt[V.unop] (by rw [← Category.assoc, ← Category.assoc, Over.w f.unop]) i (x i)
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    apply Subtype.ext
    exact Category.id_comp (x i).val
  map_comp {U V W} f g := by
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    apply Subtype.ext
    exact Category.assoc _ _ _

variable [HasProduct Loci[R,k,n]]
  (p : ∀ i, P ⟶ R i) (hp : IsLimit (Fan.mk P.X (fun i ↦ (p i).hom)))
  [HasProduct (fun _ : Fin n ↦ P.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ P.X)] [HasTuple[P.X,k,n]]

local notation "carrierMap" =>
  map k n (indexedRingFactorMap id (fun j ↦ p (choose j) ≫ r j) q hq)

/-- The original joint choices over a fixed target are represented in the slice by
any supplied pullback of the actual carrier comparison along that target. The
bijection reads the carrier leg and applies the joint-fiber comparison. -/
def selectedCarrierJointChoicesRepresentableBy {E : C}
    {fst : E ⟶ higherInfinitesimalsTuple P.X k n} {snd : E ⟶ A}
    (pb : IsPullback fst snd carrierMap y) :
    (selectedCarrierJointChoices choose r k n q hq y).RepresentableBy (Over.mk snd) where
  homEquiv {X} :=
    let e := selectedCarrierTupleFiberEquiv choose r k n p q hp hq (X.hom ≫ y)
    { toFun := fun l ↦ e ⟨l.left ≫ fst, by
        rw [Category.assoc, pb.w, ← Category.assoc]
        exact congrArg (fun a ↦ a ≫ y) (Over.w l)⟩
      invFun := fun x ↦ Over.homMk (pb.lift (e.symm x).val X.hom (e.symm x).property)
        (pb.lift_snd _ _ _)
      left_inv := fun l ↦ by
        apply Over.OverMorphism.ext
        apply pb.hom_ext
        · change pb.lift _ _ _ ≫ fst = _
          rw [pb.lift_fst, Equiv.symm_apply_apply]
        · change pb.lift _ _ _ ≫ snd = _
          rw [pb.lift_snd]
          exact (Over.w l).symm
      right_inv := fun x ↦ by
        refine (congrArg e (Subtype.ext (pb.lift_fst _ _ _))).trans (e.apply_symm_apply x) }
  homEquiv_comp {X Y} f l := by
    funext i
    apply Subtype.ext
    change (selectedCarrierTupleFiberEquiv choose r k n p q hp hq (X.hom ≫ y) _ i).val =
      f.left ≫ (selectedCarrierTupleFiberEquiv choose r k n p q hp hq (Y.hom ≫ y) _ i).val
    rw [selectedCarrierTupleFiberEquiv_apply, selectedCarrierTupleFiberEquiv_apply]
    simp only [Over.comp_left, Category.assoc]

end CategoryTheory.higherInfinitesimalsTuple
