/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroPullbackMultiplication
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.ZMod.Basic

/-!
Over `ZMod 4`, pair the dual-number augmentation with the first projection from the product
ring. The compatible square-zero pairs `(2,(2,0))` and `(ε,(0,2))` have product `2ε` in the
left factor and zero in the right factor.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped DualNumber RingObj CommRingObj

namespace SquareZeroPullbackMultiplicationTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev B := ZMod 4
private abbrev R := DualNumber B
private abbrev S := B × B
private abbrev D (A : Type) [CommRing A] := firstOrderInfinitesimals A
private abbrev T := 𝟙_ Type

private def internal {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') : A ⟶ A' :=
  ↾fun x ↦ f x

private instance {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') :
    IsRingHom (internal f) where
  zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_zero)
  one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_one)
  add_hom := ConcreteCategory.hom_ext _ _ (fun p ↦ f.map_add p.1 p.2)
  mul_hom := ConcreteCategory.hom_ext _ _ (fun p ↦ f.map_mul p.1 p.2)

private abbrev aug : R →+* B := TrivSqZeroExt.fstHom B B B
private abbrev fstRing : S →+* B := RingHom.fst B B
private abbrev f := internal aug
private abbrev g := internal fstRing
private abbrev ringCone := CommRingCat.pullbackCone
  (CommRingCat.ofHom aug) (CommRingCat.ofHom fstRing)
private abbrev P : Type := ringCone.pt
private abbrev p := internal ringCone.fst.hom
private abbrev q := internal ringCone.snd.hom
private theorem compatible : p ≫ f = q ≫ g :=
  ConcreteCategory.hom_ext _ _ fun a ↦ a.2

private def carrierLimit : IsLimit (PullbackCone.mk p q compatible) :=
  (Types.pullbackLimitCone f g).isLimit

private abbrev Q := pullback (map f) (map g)
private abbrev left := pullback.fst (map f) (map g)
private abbrev right := pullback.snd (map f) (map g)
private abbrev comparison : D P ≅ Q := diskPullbackIso compatible carrierLimit

private def a : P := ⟨((2 : R), ((2, 0) : S)), rfl⟩
private def b : P := ⟨((ε : R), ((0, 2) : S)), rfl⟩

private theorem a_sq : a * a = 0 := by
  apply Subtype.ext
  apply Prod.ext
  · apply TrivSqZeroExt.ext <;> decide
  · decide

private theorem b_sq : b * b = 0 :=
  Subtype.ext (Prod.ext DualNumber.eps_mul_eps (by decide))

private def point (x : P) (hx : x * x = 0) : T ⟶ D P :=
  firstOrderInfinitesimals.lift (↾fun _ ↦ x) (ConcreteCategory.hom_ext _ _ (fun _ ↦ hx))

private theorem point_read (x : P) (hx : x * x = 0) : ι P (point x hx PUnit.unit) = x :=
  congrArg (fun k : T ⟶ P ↦ k PUnit.unit) (firstOrderInfinitesimals.lift_ι _ _)

private def input : D P ⊗ D P := (point a a_sq PUnit.unit, point b b_sq PUnit.unit)

private theorem product_read {A : Type} [CommRing A] (x y : D A) :
    ι A (multiply A ((x, y) : D A ⊗ D A)) = ι A x * ι A y :=
  congrArg (fun k : D A ⊗ D A ⟶ A ↦ k (x, y)) (multiply_ι A)

private theorem comparison_left (x : D P) : ι R (left (comparison.hom x)) = p (ι P x) := by
  have h := (diskPullbackIso_hom_fst_assoc compatible carrierLimit (ι R)).trans (map_ι p)
  exact congrArg (fun k : D P ⟶ R ↦ k x) h

private theorem comparison_right (x : D P) : ι S (right (comparison.hom x)) = q (ι P x) := by
  have h := (diskPullbackIso_hom_snd_assoc compatible carrierLimit (ι S)).trans (map_ι q)
  exact congrArg (fun k : D P ⟶ S ↦ k x) h

-- Multiply the original disk first and read the actual ring projections of that product.
example : (ι R (left ((multiply P ≫ comparison.hom) input))).snd = 2 ∧
    ι S (right ((multiply P ≫ comparison.hom) input)) = (0, 0) := by
  change (ι R (left (comparison.hom (multiply P input)))).snd = 2 ∧
    ι S (right (comparison.hom (multiply P input))) = (0, 0)
  simp only [comparison_left, comparison_right, input, product_read, point_read]
  decide

private theorem projected_product_left (x y : Q) :
    left (diskPullbackMultiply f g ((x, y) : Q ⊗ Q)) = multiply R (left x, left y) := by
  have h : diskPullbackMultiply f g ≫ left = (left ⊗ₘ left) ≫ multiply R := by
    rw [diskPullbackMultiply, pullback.lift_fst]
  exact congrArg (fun k : Q ⊗ Q ⟶ D R ↦ k (x, y)) h

private theorem projected_product_right (x y : Q) :
    right (diskPullbackMultiply f g ((x, y) : Q ⊗ Q)) = multiply S (right x, right y) := by
  have h : diskPullbackMultiply f g ≫ right = (right ⊗ₘ right) ≫ multiply S := by
    rw [diskPullbackMultiply, pullback.lift_snd]
  exact congrArg (fun k : Q ⊗ Q ⟶ D S ↦ k (x, y)) h

-- Compare the input disks first, then compute the two projected products of the native lift.
example :
    let output := ((comparison.hom ⊗ₘ comparison.hom) ≫ diskPullbackMultiply f g) input
    (ι R (left output)).snd = 2 ∧ ι S (right output) = (0, 0) := by
  let x := comparison.hom (point a a_sq PUnit.unit)
  let y := comparison.hom (point b b_sq PUnit.unit)
  change (ι R (left (diskPullbackMultiply f g (x, y)))).snd = 2 ∧
    ι S (right (diskPullbackMultiply f g (x, y))) = (0, 0)
  simp only [projected_product_left, projected_product_right, product_read,
    x, y, comparison_left, comparison_right, point_read]
  decide

example : multiply P ≫ comparison.hom =
    (comparison.hom ⊗ₘ comparison.hom) ≫ diskPullbackMultiply f g :=
  multiply_diskPullbackIso_hom compatible carrierLimit

section MatrixTarget

private abbrev Mat := Matrix (Fin 2) (Fin 2) B

private instance : RingObj (C := Type) Mat := PointwiseRingTest.typeRingObj Mat

private abbrev scalarRing : B →+* Mat := Matrix.scalar (Fin 2)
private def scalarArrow : B ⟶ Mat := ↾fun x ↦ scalarRing x

private instance : IsRingHom scalarArrow where
  zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ scalarRing.map_zero)
  one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ scalarRing.map_one)
  add_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ scalarRing.map_add x.1 x.2)
  mul_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ scalarRing.map_mul x.1 x.2)

private instance : Mono scalarArrow := by
  apply (CategoryTheory.mono_iff_injective scalarArrow).2
  intro x y h
  have hentry := congrArg (fun m : Mat ↦ m 0 0) h
  simpa [scalarArrow, scalarRing, Matrix.scalar_apply] using hentry

private abbrev fm := f ≫ scalarArrow
private abbrev gm := g ≫ scalarArrow

private theorem compatibleMat : p ≫ fm = q ≫ gm := by
  simpa only [Category.assoc] using congrArg (fun k : P ⟶ B ↦ k ≫ scalarArrow) compatible

private theorem stripScalar (s : PullbackCone fm gm) : s.fst ≫ f = s.snd ≫ g := by
  apply (cancel_mono scalarArrow).mp
  simpa only [Category.assoc] using s.condition

private def carrierLimitMat : IsLimit (PullbackCone.mk p q compatibleMat) := by
  refine PullbackCone.IsLimit.mk _
    (fun s ↦ PullbackCone.IsLimit.lift carrierLimit s.fst s.snd (stripScalar s)) ?_ ?_ ?_
  · intro s
    exact PullbackCone.IsLimit.lift_fst carrierLimit _ _ _
  · intro s
    exact PullbackCone.IsLimit.lift_snd carrierLimit _ _ _
  · intro s m hm₁ hm₂
    apply PullbackCone.IsLimit.hom_ext carrierLimit
    · exact hm₁.trans (PullbackCone.IsLimit.lift_fst carrierLimit _ _ _).symm
    · exact hm₂.trans (PullbackCone.IsLimit.lift_snd carrierLimit _ _ _).symm

example : ¬ ∀ x y : Mat, x * y = y * x := by
  intro h
  have hentry := congrArg (fun m : Mat ↦ m 0 0)
    (h (Matrix.single 0 1 1) (Matrix.single 1 0 1))
  have hbad : (1 : B) = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single] using hentry
  exact (by decide : (1 : B) ≠ 0) hbad

example : multiply P ≫ (diskPullbackIso compatibleMat carrierLimitMat).hom =
    ((diskPullbackIso compatibleMat carrierLimitMat).hom ⊗ₘ
      (diskPullbackIso compatibleMat carrierLimitMat).hom) ≫ diskPullbackMultiply fm gm :=
  multiply_diskPullbackIso_hom compatibleMat carrierLimitMat

end MatrixTarget

end SquareZeroPullbackMultiplicationTest
