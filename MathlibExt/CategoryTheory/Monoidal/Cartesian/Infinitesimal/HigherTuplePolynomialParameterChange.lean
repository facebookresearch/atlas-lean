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
# Parameter restriction of pointed polynomial substitution

A morphism of stages restricts both the input tuple and the coefficients of the pointed
polynomials. Mapping the coefficients by the Yoneda ring homomorphism preserves their zero
constant coefficients, and the resulting substitution commutes with stage restriction.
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
  [HasProduct (fun _ : Fin m ↦ R)] [HasProduct (fun _ : Fin (k + 1) → Fin m ↦ R)]
  [HasTupleEqualizer[R,k,m]]

/-- Pulling a pointed substitution back along `f` is substitution on the restricted tuple,
with every polynomial coefficient restricted by precomposition with `f`. -/
theorem comp_pointedPolynomialSubstitution {S T : C} (f : S ⟶ T)
    (p : Fin m → MvPolynomial (Fin n) (T ⟶ R)) (hp : ∀ j, MvPolynomial.constantCoeff (p j) = 0)
    (x : T ⟶ higherInfinitesimalsTuple R k n) :
    let restrict : (T ⟶ R) →+* (S ⟶ R) := ((yonedaCommRingObj R).map f.op).hom
    f ≫ pointedPolynomialSubstitution R k p hp x =
      pointedPolynomialSubstitution R k (fun j ↦ MvPolynomial.map restrict (p j))
        (fun j ↦ by rw [MvPolynomial.constantCoeff_map, hp, map_zero]) (f ≫ x) := by
  intro restrict
  apply hom_ext R k m
  intro j
  rw [Category.assoc, pointedPolynomialSubstitution_coord, pointedPolynomialSubstitution_coord]
  change restrict (MvPolynomial.aeval (fun i ↦ x ≫ coord R k n i) (p j)) =
    MvPolynomial.aeval (fun i ↦ (f ≫ x) ≫ coord R k n i) (MvPolynomial.map restrict (p j))
  rw [MvPolynomial.map_aeval, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval₂Hom_map_hom]
  simp only [Algebra.algebraMap_self, RingHom.comp_id, RingHom.id_comp, Category.assoc]
  rfl

end CategoryTheory.higherInfinitesimalsTuple
