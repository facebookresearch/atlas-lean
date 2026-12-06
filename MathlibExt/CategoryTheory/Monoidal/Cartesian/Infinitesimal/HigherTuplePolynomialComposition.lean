/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTuplePolynomialSubstitution
public import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Identity and composition of pointed polynomial substitutions

At a single stage, the variable polynomials act as the identity on a higher tuple.
Applying a family `p` and then a family `q` amounts to substituting the expressions of `p`
into each polynomial of `q`. If both families vanish at the origin, so does the composite.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe v u

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

/-- Substituting zero-constant polynomials into a zero-constant polynomial preserves its
zero constant coefficient. -/
theorem constantCoeff_bind₁_of_pointed {A I J : Type*} [CommSemiring A]
    (p : J → MvPolynomial I A) (hp : ∀ j, MvPolynomial.constantCoeff (p j) = 0)
    (q : MvPolynomial J A) (hq : MvPolynomial.constantCoeff q = 0) :
    MvPolynomial.constantCoeff (MvPolynomial.bind₁ p q) = 0 := by
  have he : (fun j ↦ MvPolynomial.aeval (0 : I → A) (p j)) = (0 : J → A) := by
    funext j
    simp [hp j]
  calc
    MvPolynomial.constantCoeff (MvPolynomial.bind₁ p q) =
        MvPolynomial.aeval (0 : I → A) (MvPolynomial.bind₁ p q) := by simp
    _ = MvPolynomial.aeval (0 : J → A) q := by rw [MvPolynomial.aeval_bind₁, he]
    _ = 0 := by simp [hq]

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] (k : ℕ) {n m l : ℕ}
  [HasProduct (fun _ : Fin n ↦ R)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R)]
  [HasTupleEqualizer[R,k,n]]

local notation "D[" a "]" => higherInfinitesimalsTuple R k a

/-- Evaluating the variables alone leaves the actual generalized tuple unchanged. -/
@[simp]
theorem pointedPolynomialSubstitution_X {T : C} (x : T ⟶ D[n]) :
    pointedPolynomialSubstitution R k (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (T ⟶ R))
      (fun _ ↦ by simp) x = x := by
  apply hom_ext R k n
  intro i
  rw [pointedPolynomialSubstitution_coord, MvPolynomial.aeval_X]

variable [HasProduct (fun _ : Fin m ↦ R)] [HasProduct (fun _ : Fin (k + 1) → Fin m ↦ R)]
  [HasTupleEqualizer[R,k,m]]
  [HasProduct (fun _ : Fin l ↦ R)] [HasProduct (fun _ : Fin (k + 1) → Fin l ↦ R)]
  [HasTupleEqualizer[R,k,l]]

/-- Applying the family `p` and then the family `q` at the same stage evaluates
`MvPolynomial.bind₁ p (q j)` at each output label `j`. -/
theorem pointedPolynomialSubstitution_comp {T : C}
    (p : Fin m → MvPolynomial (Fin n) (T ⟶ R)) (hp : ∀ j, MvPolynomial.constantCoeff (p j) = 0)
    (q : Fin l → MvPolynomial (Fin m) (T ⟶ R)) (hq : ∀ j, MvPolynomial.constantCoeff (q j) = 0)
    (x : T ⟶ D[n]) :
    pointedPolynomialSubstitution R k q hq (pointedPolynomialSubstitution R k p hp x) =
      pointedPolynomialSubstitution R k (fun j ↦ MvPolynomial.bind₁ p (q j))
        (fun j ↦ constantCoeff_bind₁_of_pointed p hp (q j) (hq j)) x := by
  apply hom_ext R k l
  intro j
  simp only [pointedPolynomialSubstitution_coord, MvPolynomial.aeval_bind₁]

end CategoryTheory.higherInfinitesimalsTuple
