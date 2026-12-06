/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleLinearSubstitution
public import Mathlib.Data.Matrix.Mul

/-!
# Composition of linear substitution on higher tuples

On the coordinates of a generalized tuple, substitution is ordinary matrix-vector
multiplication in the ring of generalized scalars at that stage. Applying `a` then `b`
is thus substitution by `b * a`. For matrices depending on a parameter, both substitutions
use the same parameter via the Cartesian pairing.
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
  (R : C) [CommRingObj R] (k : ℕ) {l m n : ℕ}
  [HasProduct (fun _ : Fin n ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R)] [HasTupleEqualizer[R,k,n]]

local notation "D[" a "]" => higherInfinitesimalsTuple R k a

/-- Substituting with the identity matrix leaves the generalized tuple unchanged. -/
@[simp]
theorem linearSubstitution_one {T : C} (x : T ⟶ D[n]) :
    linearSubstitution R k (fun j i ↦ (1 : Matrix (Fin n) (Fin n) (T ⟶ R)) j i) x = x := by
  apply hom_ext R k n
  intro i
  rw [linearSubstitution_coord]
  exact congrFun (Matrix.one_mulVec (fun j ↦ x ≫ coord R k n j)) i

variable [HasProduct (fun _ : Fin m ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin m ↦ R)] [HasTupleEqualizer[R,k,m]]
  [HasProduct (fun _ : Fin l ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin l ↦ R)] [HasTupleEqualizer[R,k,l]]

/-- At a common stage, applying `a` and then `b` is substitution by the matrix `b * a`. -/
theorem linearSubstitution_comp {T : C} (a : Matrix (Fin m) (Fin n) (T ⟶ R))
    (b : Matrix (Fin l) (Fin m) (T ⟶ R)) (x : T ⟶ D[n]) :
    linearSubstitution R k (fun j i ↦ b j i) (linearSubstitution R k (fun j i ↦ a j i) x) =
      linearSubstitution R k (fun j i ↦ (b * a) j i) x := by
  apply hom_ext R k l
  intro i
  simp only [linearSubstitution_coord]
  exact congrFun (Matrix.mulVec_mulVec (fun j ↦ x ≫ coord R k n j) b a) i

/-- Two parameterized substitutions that share a parameter are the substitution by `b * a`.
The second substitution is fed the original parameter paired with the output of the first. -/
@[reassoc]
theorem linearSubstitutionMap_comp (S : C) (a : Matrix (Fin m) (Fin n) (S ⟶ R))
    (b : Matrix (Fin l) (Fin m) (S ⟶ R)) :
    CartesianMonoidalCategory.lift (fst S D[n]) (linearSubstitutionMap R k S (fun j i ↦ a j i)) ≫
      linearSubstitutionMap R k S (fun j i ↦ b j i) =
        linearSubstitutionMap R k S (fun j i ↦ (b * a) j i) := by
  rw [lift_linearSubstitutionMap]
  let restrict : (S ⟶ R) →+* (S ⊗ D[n] ⟶ R) :=
    ((yonedaCommRingObj R).map (op (fst S D[n]))).hom
  change linearSubstitution R k (fun j i ↦ b.map restrict j i)
      (linearSubstitution R k (fun j i ↦ a.map restrict j i) (snd S D[n])) =
    linearSubstitution R k (fun j i ↦ (b * a).map restrict j i) (snd S D[n])
  exact (linearSubstitution_comp R k (a.map restrict) (b.map restrict) (snd S D[n])).trans
    (congrArg (fun matrix : Matrix (Fin l) (Fin n) (S ⊗ D[n] ⟶ R) ↦
      linearSubstitution R k (fun j i ↦ matrix j i) (snd S D[n])) Matrix.map_mul.symm)

end CategoryTheory.higherInfinitesimalsTuple
