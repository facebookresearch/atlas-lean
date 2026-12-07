/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackMultiplication
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Prod
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
Three copies of the projection `B × (B × B) → B`, with `B` the dual numbers over `ZMod 4`,
have a common mixed product `2ε` in the base. The two other entries in the factors have
products `(2ε,0)`, `(0,2ε)`, and `(2ε,2ε)`, respectively.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped DualNumber RingObj CommRingObj

namespace SquareZeroWidePullbackMultiplicationTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev K := ZMod 4
private abbrev B := DualNumber K
private abbrev F := B × (B × B)
private abbrev J := Fin 3
private abbrev P := B × (J → B × B)
private abbrev T := 𝟙_ Type
private abbrev D (A : Type) [CommRing A] := firstOrderInfinitesimals A

private def internal {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') : A ⟶ A' :=
  ↾fun x ↦ f x

private instance {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') :
    IsRingHom (internal f) where
  zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_zero)
  one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_one)
  add_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ f.map_add x.1 x.2)
  mul_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ f.map_mul x.1 x.2)

private def factorRing (j : J) : P →+* F where
  toFun x := (x.1, x.2 j)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private abbrev f (_ : J) : F ⟶ B := internal (RingHom.fst B (B × B))
private abbrev b : P ⟶ B := internal (RingHom.fst B (J → B × B))
private abbrev p (j : J) := internal (factorRing j)
private theorem compatible (j : J) : p j ≫ f j = b := rfl

private def carrierLimit : IsLimit (WidePullbackCone.mk b p compatible) := by
  refine WidePullbackCone.IsLimit.mk _ (fun s ↦ ↾fun x ↦ (s.base x, fun j ↦ (s.π j x).2)) ?_ ?_ ?_
  · intro s
    rfl
  · intro s j
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (congrArg (fun k : s.pt ⟶ B ↦ k x) (s.condition j)).symm rfl
  · intro s m hb hp
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (congrArg (fun k : s.pt ⟶ B ↦ k x) hb)
      (funext fun j ↦ congrArg (fun k : s.pt ⟶ F ↦ (k x).2) (hp j))

private def aux (j : J) : B × B :=
  (if j = 1 then 0 else ε, if j = 0 then 0 else ε)

private def x : P := (2, fun _ ↦ (2, 2))
private def y : P := (ε, aux)

private theorem two_sq : (2 : B) * 2 = 0 := by apply TrivSqZeroExt.ext <;> decide
private theorem x_sq : x * x = 0 :=
  Prod.ext two_sq (funext fun _ ↦ Prod.ext two_sq two_sq)
private theorem aux_sq (j : J) : aux j * aux j = 0 := by
  fin_cases j <;> apply Prod.ext <;> apply TrivSqZeroExt.ext <;> decide
private theorem y_sq : y * y = 0 := Prod.ext DualNumber.eps_mul_eps (funext aux_sq)

private def point (a : P) (ha : a * a = 0) : T ⟶ D P :=
  lift (↾fun _ ↦ a) (ConcreteCategory.hom_ext _ _ fun _ ↦ ha)

private theorem point_read (a : P) (ha : a * a = 0) : ι P (point a ha PUnit.unit) = a :=
  congrArg (fun k : T ⟶ P ↦ k PUnit.unit) (lift_ι _ _)

private def input : D P ⊗ D P := (point x x_sq PUnit.unit, point y y_sq PUnit.unit)
private abbrev arrows (j : J) := map (f j)
private abbrev Q := widePullback (D B) (fun _ : J ↦ D F) arrows
private abbrev qb := WidePullback.base arrows
private abbrev qp := WidePullback.π arrows
private abbrev comparison : D P ≅ Q := diskWidePullbackIso compatible carrierLimit

private theorem multiply_read {A : Type} [CommRing A] (u v : D A) :
    ι A (multiply A ((u, v) : D A ⊗ D A)) = ι A u * ι A v :=
  congrArg (fun k : D A ⊗ D A ⟶ A ↦ k (u, v)) (multiply_ι A)

private theorem base_compare (z : D P) : ι B (qb (comparison.hom z)) = b (ι P z) := by
  have he := (diskWidePullbackIso_hom_base_assoc compatible carrierLimit (ι B)).trans (map_ι b)
  exact congrArg (fun k : D P ⟶ B ↦ k z) he

private theorem factor_compare (j : J) (z : D P) : ι F (qp j (comparison.hom z)) = p j (ι P z) := by
  have he := (diskWidePullbackIso_hom_π_assoc compatible carrierLimit j (ι F)).trans (map_ι (p j))
  exact congrArg (fun k : D P ⟶ F ↦ k z) he

private def read (z : Q) : K × (J → K × (K × K)) :=
  ((ι B (qb z)).snd, fun j ↦
    let v := ι F (qp j z)
    (v.1.snd, (v.2.1.snd, v.2.2.snd)))

private def expected (j : J) : K × (K × K) := (2, (if j = 1 then 0 else 2, if j = 0 then 0 else 2))

-- Compute the carrier disk product before making the comparison.
example : read ((multiply P ≫ comparison.hom) input) = (2, expected) := by
  change read (comparison.hom (multiply P input)) = (2, expected)
  unfold read
  simp only [base_compare, factor_compare, input, multiply_read, point_read]
  apply Prod.ext
  · decide
  · funext j
    fin_cases j <;> decide

private theorem base_product (u v : Q) :
    qb (diskWidePullbackMultiply f ((u, v) : Q ⊗ Q)) = multiply B (qb u, qb v) := by
  have he : diskWidePullbackMultiply f ≫ qb = (qb ⊗ₘ qb) ≫ multiply B := by
    rw [diskWidePullbackMultiply, WidePullback.lift_base]
  exact congrArg (fun k : Q ⊗ Q ⟶ D B ↦ k (u, v)) he

private theorem factor_product (j : J) (u v : Q) :
    qp j (diskWidePullbackMultiply f ((u, v) : Q ⊗ Q)) = multiply F (qp j u, qp j v) := by
  have he : diskWidePullbackMultiply f ≫ qp j = (qp j ⊗ₘ qp j) ≫ multiply F := by
    rw [diskWidePullbackMultiply, WidePullback.lift_π]
  exact congrArg (fun k : Q ⊗ Q ⟶ D F ↦ k (u, v)) he

-- Compute the base and three separate products through the actual wide lift.
example : read (((comparison.hom ⊗ₘ comparison.hom) ≫ diskWidePullbackMultiply f) input) =
    (2, expected) := by
  let u := comparison.hom (point x x_sq PUnit.unit)
  let v := comparison.hom (point y y_sq PUnit.unit)
  change read (diskWidePullbackMultiply f (u, v)) = (2, expected)
  unfold read
  simp only [base_product, factor_product, multiply_read, u, v, base_compare, factor_compare,
    point_read]
  apply Prod.ext
  · decide
  · funext j
    fin_cases j <;> decide

example : multiply P ≫ comparison.hom =
    (comparison.hom ⊗ₘ comparison.hom) ≫ diskWidePullbackMultiply f :=
  multiply_diskWidePullbackIso_hom compatible carrierLimit

example : multiply P ≫ comparison.hom =
    (comparison.hom ⊗ₘ comparison.hom) ≫ diskWidePullbackMultiplyAt f 1 :=
  multiply_diskWidePullbackIso_hom_at compatible carrierLimit 1

end SquareZeroWidePullbackMultiplicationTest
