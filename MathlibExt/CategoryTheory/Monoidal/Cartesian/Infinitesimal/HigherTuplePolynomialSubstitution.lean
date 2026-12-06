/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherInfinitesimals
public import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Pointed polynomial substitution on higher infinitesimal tuples

A polynomial with zero constant coefficient belongs to the ideal of the variables.
Evaluation at an order-`k` tuple kills the `(k+1)`-st power of this ideal. Consequently,
evaluating a family of pointed polynomials on one such tuple gives another order-`k` tuple.
The equations use words with repetitions, not just products of distinct output coordinates.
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

private theorem mem_idealOfVars_of_constantCoeff_eq_zero {I A : Type*} [CommSemiring A]
    (p : MvPolynomial I A) (h : MvPolynomial.constantCoeff p = 0) :
    p ∈ MvPolynomial.idealOfVars I A := by
  rw [← pow_one (MvPolynomial.idealOfVars I A), MvPolynomial.mem_pow_idealOfVars_iff']
  intro e he
  have he0 : e.degree = 0 := by omega
  rw [(Finsupp.degree_eq_zero_iff e).1 he0]
  exact h

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] (k : ℕ) {n m : ℕ}
  [HasProduct (fun _ : Fin n ↦ R)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R)]
  [HasTupleEqualizer[R,k,n]]

local notation "D[" a "]" => higherInfinitesimalsTuple R k a

/-- On a tuple of order `k`, evaluation kills the `(k+1)`-st power of the ideal of variables. -/
theorem pow_idealOfVars_le_ker_aeval {T : C} (x : T ⟶ D[n]) :
    MvPolynomial.idealOfVars (Fin n) (T ⟶ R) ^ (k + 1) ≤
      RingHom.ker (MvPolynomial.aeval (fun i ↦ x ≫ coord R k n i)).toRingHom := by
  rw [MvPolynomial.pow_idealOfVars_eq_span, Ideal.span_le]
  rintro _ ⟨e, he, rfl⟩
  have hdeg : (∑ i, e i) = k + 1 := (Finsupp.degree_eq_sum e).symm.trans he
  have hz := (forall_prod_comp_eq_zero_iff_forall_prod_pow_eq_zero
    (order := k) (fun i ↦ x ≫ coord R k n i)).1 (prod_coord R k n x) e hdeg
  change MvPolynomial.monomial e 1 ∈
    RingHom.ker (MvPolynomial.aeval (fun i ↦ x ≫ coord R k n i)).toRingHom
  rw [RingHom.mem_ker]
  change MvPolynomial.aeval (fun i ↦ x ≫ coord R k n i) (MvPolynomial.monomial e 1) = 0
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), hz, mul_zero]

/-- A word of length `k+1` in the evaluations of pointed polynomials on an order-`k` tuple
vanishes. Each factor belongs to the ideal of variables before evaluation. -/
theorem prod_aeval_pointed {T : C} (p : Fin m → MvPolynomial (Fin n) (T ⟶ R))
    (hp : ∀ j, MvPolynomial.constantCoeff (p j) = 0) (x : T ⟶ D[n])
    (word : Fin (k + 1) → Fin m) :
    (∏ j, MvPolynomial.aeval (fun i ↦ x ≫ coord R k n i) (p (word j))) = 0 := by
  let I := MvPolynomial.idealOfVars (Fin n) (T ⟶ R)
  have hmem : (∏ j, p (word j)) ∈ I ^ (k + 1) := by
    rw [← Fin.prod_const (k + 1) I]
    exact Ideal.prod_mem_prod fun j _ ↦ mem_idealOfVars_of_constantCoeff_eq_zero _ (hp (word j))
  rw [← map_prod]
  exact pow_idealOfVars_le_ker_aeval R k x hmem

variable [HasProduct (fun _ : Fin m ↦ R)] [HasProduct (fun _ : Fin (k + 1) → Fin m ↦ R)]
  [HasTupleEqualizer[R,k,m]]

/-- Evaluate a family of pointed polynomials on one higher tuple at the same stage `T`,
using the generalized-element ring `T ⟶ R` as the coefficient ring. -/
def pointedPolynomialSubstitution {T : C} (p : Fin m → MvPolynomial (Fin n) (T ⟶ R))
    (hp : ∀ j, MvPolynomial.constantCoeff (p j) = 0) (x : T ⟶ D[n]) : T ⟶ D[m] :=
  lift R k m (fun j ↦ MvPolynomial.aeval (fun i ↦ x ≫ coord R k n i) (p j))
    (prod_aeval_pointed R k p hp x)

/-- The output coordinate is the evaluation of its polynomial on the input coordinates. -/
@[reassoc (attr := simp)]
theorem pointedPolynomialSubstitution_coord {T : C} (p : Fin m → MvPolynomial (Fin n) (T ⟶ R))
    (hp : ∀ j, MvPolynomial.constantCoeff (p j) = 0) (x : T ⟶ D[n]) (j : Fin m) :
    pointedPolynomialSubstitution R k p hp x ≫ coord R k m j =
      MvPolynomial.aeval (fun i ↦ x ≫ coord R k n i) (p j) :=
  lift_coord R k m _ _ j

end CategoryTheory.higherInfinitesimalsTuple
