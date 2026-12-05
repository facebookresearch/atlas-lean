/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PolynomialLocus
public import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.Data.ZMod.Basic

/-!
Consumer checks for the finite-polynomial classifier, including an integer-coefficient system
with two different equations, a simultaneous reindexing of variables and equations, and a
nontrivial equation over `ZMod 2`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

namespace PolynomialLocusTest

section Abstract

universe v u uK

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] {k : Type uK} [CommRing k] (σ : k →+* (𝟙_ C ⟶ R))
  [HasFiniteProducts C] [HasEqualizers C]
  {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) k)

example {S T : C} (q : S ⟶ T) (x : T ⟶ R) :
    PolynomialLocus.scalarRestriction R σ q x = q ≫ x :=
  PolynomialLocus.scalarRestriction_apply R σ q x

example {T : C} (a : k) :
    letI := PolynomialLocus.scalarAlgebra R σ T
    algebraMap k (T ⟶ R) a = toUnit T ≫ σ a :=
  PolynomialLocus.scalarAlgebra_algebraMap R σ T a

example {T : C} (t : T ⟶ ∏ᶜ fun _ : Fin n ↦ R) (j : Fin m) :
    (t ≫ PolynomialLocus.tupleMap R σ p) ≫ Pi.π (fun _ : Fin m ↦ R) j =
      PolynomialLocus.eval R σ (p j) (fun i ↦ t ≫ Pi.π (fun _ : Fin n ↦ R) i) :=
  PolynomialLocus.comp_tupleMap_π R σ p t j

example : IsPullback (polynomialLocus.ι R σ p) (toUnit _)
    (PolynomialLocus.tupleMap R σ p) (PolynomialLocus.zeroPoint R (Fin m)) :=
  polynomialLocus.isPullback R σ p

example {T : C} (x : Fin n → (T ⟶ R)) (hx : ∀ j, PolynomialLocus.eval R σ (p j) x = 0) :
    ∃! z : T ⟶ polynomialLocus R σ p, ∀ i, z ≫ polynomialLocus.coord R σ p i = x i := by
  refine ⟨(polynomialLocus.homEquiv R σ p T).symm ⟨x, hx⟩, ?_, ?_⟩
  · intro i
    simp
  · intro z hz
    apply polynomialLocus.hom_ext R σ p
    intro i
    simpa using hz i

example {S T : C} (q : S ⟶ T) (z : T ⟶ polynomialLocus R σ p) :
    (polynomialLocus.homEquiv R σ p S (q ≫ z)).1 =
      fun i ↦ q ≫ (polynomialLocus.homEquiv R σ p T z).1 i :=
  polynomialLocus.homEquiv_comp R σ p q z

example {S T : C} (q : S ⟶ T) (x : Fin n → (T ⟶ R)) (i : Fin n)
    (hx : ∀ j, PolynomialLocus.eval R σ (p j) x = 0) :
    q ≫ polynomialLocus.lift R σ p x hx ≫ polynomialLocus.coord R σ p i = q ≫ x i := by
  rw [← Category.assoc, polynomialLocus.comp_lift, polynomialLocus.lift_coord]

end Abstract

section Types

attribute [local instance] PointwiseRingTest.typeCommRingObj

open MvPolynomial (C X)

private def globalScalar (S : Type) [CommRing S] : S →+* (𝟙_ Type ⟶ S) where
  toFun value := ↾fun _ ↦ value
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def equations : Bool → MvPolynomial (Fin 2) ℤ
  | false => X 0 - C 2
  | true => X 1 - X 0 * X 0

private def tuple : Fin 2 → (𝟙_ Type ⟶ ℤ) := fun i ↦ ↾fun _ ↦ if i = 0 then 2 else 4

private theorem tuple_solves (j : Bool) : PolynomialLocus.eval ℤ (globalScalar ℤ) (equations j) tuple = 0 := by
  let _ := PolynomialLocus.scalarAlgebra ℤ (globalScalar ℤ) (𝟙_ Type)
  ext parameter
  cases j
  · change (MvPolynomial.aeval tuple (X 0 - C 2)) parameter = 0
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    change (2 : ℤ) - 2 = 0
    decide
  · change (MvPolynomial.aeval tuple (X 1 - X 0 * X 0)) parameter = 0
    simp only [map_sub, map_mul, MvPolynomial.aeval_X]
    change (4 : ℤ) - 2 * 2 = 0
    decide

private def solution : 𝟙_ Type ⟶ polynomialLocus ℤ (globalScalar ℤ) equations :=
  (polynomialLocus.homEquiv ℤ (globalScalar ℤ) equations (𝟙_ Type)).symm ⟨tuple, tuple_solves⟩

example : (solution ≫ polynomialLocus.coord ℤ (globalScalar ℤ) equations 1) PUnit.unit = 4 := by
  rw [solution, polynomialLocus.homEquiv_symm_coord]
  rfl

private abbrev swapVariable : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
private abbrev swapEquation : Bool ≃ Bool := Equiv.swap false true
private abbrev swapped (j : Bool) := MvPolynomial.rename swapVariable (equations (swapEquation j))

example : ((solution ≫ (polynomialLocus.reindexIso ℤ (globalScalar ℤ) equations
      swapVariable swapEquation).hom) ≫ polynomialLocus.coord ℤ (globalScalar ℤ) swapped 0)
      PUnit.unit = 4 := by
  rw [Category.assoc, polynomialLocus.reindexIso_hom_coord, solution,
    polynomialLocus.homEquiv_symm_coord]
  rfl

example (i : Fin 2) :
    (polynomialLocus.reindexIso ℤ (globalScalar ℤ) equations swapVariable swapEquation).inv ≫
        polynomialLocus.coord ℤ (globalScalar ℤ) equations i =
      polynomialLocus.coord ℤ (globalScalar ℤ) swapped (swapVariable i) :=
  polynomialLocus.reindexIso_inv_coord ℤ (globalScalar ℤ) equations swapVariable swapEquation i

private def charTwoEquation (_ : Unit) : MvPolynomial Unit (ZMod 2) := X () + C 1

example : ∃ z : 𝟙_ Type ⟶ polynomialLocus (ZMod 2) (globalScalar (ZMod 2)) charTwoEquation,
    z ≫ polynomialLocus.coord (ZMod 2) (globalScalar (ZMod 2)) charTwoEquation () = 1 := by
  let x (_ : Unit) : 𝟙_ Type ⟶ ZMod 2 := 1
  have hx (j : Unit) : PolynomialLocus.eval (ZMod 2) (globalScalar (ZMod 2)) (charTwoEquation j) x = 0 := by
    let _ := PolynomialLocus.scalarAlgebra (ZMod 2) (globalScalar (ZMod 2)) (𝟙_ Type)
    ext parameter
    change (MvPolynomial.aeval x (X () + C 1)) parameter = 0
    simp only [map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    change (1 : ZMod 2) + 1 = 0
    decide
  exact ⟨polynomialLocus.lift _ _ _ x hx, polynomialLocus.lift_coord _ _ _ x hx ()⟩

end Types

end PolynomialLocusTest
