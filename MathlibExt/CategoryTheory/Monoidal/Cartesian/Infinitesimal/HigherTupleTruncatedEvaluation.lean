/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTuplePolynomialSubstitution

/-!
# Evaluation of total-degree residues on higher infinitesimal tuples

Evaluation on an order-`k` tuple kills the `(k+1)`-st power of the ideal of variables.
It therefore descends uniquely to the native ideal quotient. In particular, a pointed
substitution depends only on the classes of its coordinate polynomials in that quotient.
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

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] (k : ℕ) {n m : ℕ}
  [HasProduct (fun _ : Fin n ↦ R)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R)]
  [HasTupleEqualizer[R,k,n]]

local notation "D[" a "]" => higherInfinitesimalsTuple R k a
local notation "I[" A "]" => MvPolynomial.idealOfVars (Fin n) A ^ (k + 1)

/-- Polynomial evaluation on the tuple, descended to the quotient by the degree bound. -/
@[no_expose]
def truncatedEvaluation {T : C} (x : T ⟶ D[n]) :
    (MvPolynomial (Fin n) (T ⟶ R) ⧸ I[T ⟶ R]) →ₐ[T ⟶ R] (T ⟶ R) :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (fun i ↦ x ≫ coord R k n i))
    (fun _ hp ↦ RingHom.mem_ker.mp (pow_idealOfVars_le_ker_aeval R k x hp))

/-- Composing the descent with the native quotient map gives the original evaluation. -/
theorem truncatedEvaluation_comp_mk {T : C} (x : T ⟶ D[n]) :
    (truncatedEvaluation R k x).comp (Ideal.Quotient.mkₐ (T ⟶ R) I[T ⟶ R]) =
      MvPolynomial.aeval (fun i ↦ x ≫ coord R k n i) :=
  Ideal.Quotient.liftₐ_comp _ _ _

/-- The value of the class of a polynomial is its evaluation on the tuple. -/
@[simp]
theorem truncatedEvaluation_mk {T : C} (x : T ⟶ D[n]) (p : MvPolynomial (Fin n) (T ⟶ R)) :
    truncatedEvaluation R k x (Ideal.Quotient.mkₐ (T ⟶ R) I[T ⟶ R] p) =
      MvPolynomial.aeval (fun i ↦ x ≫ coord R k n i) p :=
  AlgHom.congr_fun (truncatedEvaluation_comp_mk R k x) p

/-- Evaluating the residue of a variable recovers the corresponding tuple coordinate. -/
@[simp]
theorem truncatedEvaluation_X {T : C} (x : T ⟶ D[n]) (i : Fin n) :
    truncatedEvaluation R k x (Ideal.Quotient.mkₐ (T ⟶ R) I[T ⟶ R] (MvPolynomial.X i)) =
      x ≫ coord R k n i :=
  (truncatedEvaluation_mk R k x (MvPolynomial.X i)).trans (MvPolynomial.aeval_X _ _)

/-- The coordinate readbacks on the variable residues determine the algebra descent uniquely. -/
theorem truncatedEvaluation_unique {T : C} (x : T ⟶ D[n])
    (f : (MvPolynomial (Fin n) (T ⟶ R) ⧸ I[T ⟶ R]) →ₐ[T ⟶ R] (T ⟶ R))
    (h : ∀ i, f (Ideal.Quotient.mkₐ (T ⟶ R) I[T ⟶ R] (MvPolynomial.X i)) = x ≫ coord R k n i) :
    f = truncatedEvaluation R k x := by
  apply Ideal.Quotient.algHom_ext (T ⟶ R)
  apply MvPolynomial.algHom_ext
  intro i
  exact (h i).trans (truncatedEvaluation_X R k x i).symm

variable [HasProduct (fun _ : Fin m ↦ R)] [HasProduct (fun _ : Fin (k + 1) → Fin m ↦ R)]
  [HasTupleEqualizer[R,k,m]]

/-- Each coordinate of a pointed substitution is evaluation of the polynomial's residue. -/
theorem pointedPolynomialSubstitution_coord_residue {T : C}
    (p : Fin m → MvPolynomial (Fin n) (T ⟶ R)) (hp : ∀ j, MvPolynomial.constantCoeff (p j) = 0)
    (x : T ⟶ D[n]) (j : Fin m) :
    pointedPolynomialSubstitution R k p hp x ≫ coord R k m j =
      truncatedEvaluation R k x (Ideal.Quotient.mkₐ (T ⟶ R) I[T ⟶ R] (p j)) :=
  (pointedPolynomialSubstitution_coord R k p hp x j).trans (truncatedEvaluation_mk R k x _).symm

/-- Pointed polynomial families with equal residues define the same substituted tuple. -/
theorem pointedPolynomialSubstitution_congr_residue {T : C}
    (p q : Fin m → MvPolynomial (Fin n) (T ⟶ R))
    (hp : ∀ j, MvPolynomial.constantCoeff (p j) = 0)
    (hq : ∀ j, MvPolynomial.constantCoeff (q j) = 0)
    (x : T ⟶ D[n]) (h : ∀ j, Ideal.Quotient.mkₐ (T ⟶ R) I[T ⟶ R] (p j) =
      Ideal.Quotient.mkₐ (T ⟶ R) I[T ⟶ R] (q j)) :
    pointedPolynomialSubstitution R k p hp x = pointedPolynomialSubstitution R k q hq x := by
  apply hom_ext R k m
  intro j
  simp only [pointedPolynomialSubstitution_coord_residue, h]

end CategoryTheory.higherInfinitesimalsTuple
