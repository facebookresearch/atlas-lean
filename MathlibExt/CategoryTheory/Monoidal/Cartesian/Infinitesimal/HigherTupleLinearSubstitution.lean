/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherInfinitesimals

/-!
# Linear coordinate substitution on higher infinitesimal tuples

A matrix over an internal commutative ring acts on the coordinates of one tuple without
increasing its order. Expanding a word of length `k+1` in the output coordinates gives a
sum indexed by choices of one input label at every word position. Each summand contains a
vanishing input word of length `k+1`; the choices may repeat labels.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (fst snd toUnit)
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe v u

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] (k : ℕ) {m n : ℕ}
  [HasProduct (fun _ : Fin n ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R)] [HasTupleEqualizer[R,k,n]]

local notation "D[" a "]" => higherInfinitesimalsTuple R k a

/-- Every length-`k+1` word in the rows of a linear substitution on one higher tuple vanishes. -/
theorem prod_linearForms {T : C} (a : Fin m → Fin n → (T ⟶ R)) (x : T ⟶ D[n])
    (word : Fin (k + 1) → Fin m) :
    (∏ j, ∑ i, a (word j) i * (x ≫ coord R k n i)) = 0 := by
  rw [Fintype.prod_sum]
  refine Finset.sum_eq_zero fun labels _ ↦ ?_
  rw [Finset.prod_mul_distrib, prod_coord R k n x labels, mul_zero]

variable [HasProduct (fun _ : Fin m ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin m ↦ R)] [HasTupleEqualizer[R,k,m]]

/-- Apply a matrix of generalized ring elements to a higher tuple at the same stage. -/
def linearSubstitution {T : C} (a : Fin m → Fin n → (T ⟶ R)) (x : T ⟶ D[n]) : T ⟶ D[m] :=
  lift R k m (fun j ↦ ∑ i, a j i * (x ≫ coord R k n i)) (prod_linearForms R k a x)

/-- The output coordinate is the linear form given by the corresponding row. -/
@[reassoc (attr := simp)]
theorem linearSubstitution_coord {T : C} (a : Fin m → Fin n → (T ⟶ R)) (x : T ⟶ D[n])
    (j : Fin m) : linearSubstitution R k a x ≫ coord R k m j =
      ∑ i, a j i * (x ≫ coord R k n i) :=
  lift_coord R k m _ _ j

/-- Restricting the stage pulls back both the coefficient matrix and the input tuple. -/
theorem comp_linearSubstitution {S T : C} (f : S ⟶ T) (a : Fin m → Fin n → (T ⟶ R))
    (x : T ⟶ D[n]) : f ≫ linearSubstitution R k a x =
      linearSubstitution R k (fun j i ↦ f ≫ a j i) (f ≫ x) := by
  apply hom_ext R k m
  intro j
  rw [Category.assoc, linearSubstitution_coord, linearSubstitution_coord]
  let restrict : (T ⟶ R) →+* (S ⟶ R) := ((yonedaCommRingObj R).map (op f)).hom
  change restrict (∑ i, a j i * (x ≫ coord R k n i)) = _
  rw [map_sum]
  simp only [map_mul, Category.assoc]
  rfl

/-- A matrix with coefficients on `S` induces an order-preserving map `S ⊗ Dₖ(n) ⟶ Dₖ(m)`. -/
def linearSubstitutionMap (S : C) (a : Fin m → Fin n → (S ⟶ R)) : S ⊗ D[n] ⟶ D[m] :=
  linearSubstitution R k (fun j i ↦ fst S D[n] ≫ a j i) (snd S D[n])

/-- Evaluating the parameterized map uses the matrix pulled back to the chosen stage. -/
theorem lift_linearSubstitutionMap {S T : C} (f : T ⟶ S) (a : Fin m → Fin n → (S ⟶ R))
    (x : T ⟶ D[n]) : CartesianMonoidalCategory.lift f x ≫ linearSubstitutionMap R k S a =
      linearSubstitution R k (fun j i ↦ f ≫ a j i) x := by
  rw [linearSubstitutionMap, comp_linearSubstitution]
  simp only [CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd]

/-- At a chosen parameter and tuple, the map reads the corresponding row of the matrix. -/
theorem lift_linearSubstitutionMap_coord {S T : C} (f : T ⟶ S) (a : Fin m → Fin n → (S ⟶ R))
    (x : T ⟶ D[n]) (j : Fin m) :
    CartesianMonoidalCategory.lift f x ≫ linearSubstitutionMap R k S a ≫ coord R k m j =
      ∑ i, (f ≫ a j i) * (x ≫ coord R k n i) := by
  rw [← Category.assoc, lift_linearSubstitutionMap, linearSubstitution_coord]

end CategoryTheory.higherInfinitesimalsTuple
