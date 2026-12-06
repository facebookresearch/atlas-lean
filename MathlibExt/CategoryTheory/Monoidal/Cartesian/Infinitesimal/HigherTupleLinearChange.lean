/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
 MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleLinearSubstitutionComposition

/-!
# Invertible parameter-dependent changes of higher tuple coordinates

A matrix unit over the ring of scalars on `S` gives an isomorphism of `S ⊗ Dₖ(n)` that fixes
its projection to `S`. The inverse uses the inverse matrix at that same parameter.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (fst snd toUnit)
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] (k n : ℕ)
  [HasProduct (fun _ : Fin n ↦ R)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R)]
  [HasEqualizer (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ C ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))]
  (S : C)

local notation "D" => higherInfinitesimalsTuple R k n
local notation "M" => Matrix (Fin n) (Fin n) (S ⟶ R)

private def keepParameter (a : M) : S ⊗ D ⟶ S ⊗ D :=
  CartesianMonoidalCategory.lift (fst S D) (linearSubstitutionMap R k S (fun j i ↦ a j i))

private theorem keepParameter_comp (a b : M) :
    keepParameter R k n S a ≫ keepParameter R k n S b = keepParameter R k n S (b * a) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [keepParameter]
  · simpa only [keepParameter, Category.assoc, CartesianMonoidalCategory.lift_snd] using
      linearSubstitutionMap_comp R k S a b

private theorem keepParameter_one : keepParameter R k n S 1 = 𝟙 (S ⊗ D) := by
  have h : (fun j i ↦ fst S D ≫ (1 : M) j i) =
      fun j i ↦ (1 : Matrix (Fin n) (Fin n) (S ⊗ D ⟶ R)) j i := by
    funext j i
    simp only [Matrix.one_apply]
    split <;> simp [AddMonObj.comp_zero]
  rw [keepParameter, linearSubstitutionMap, h, linearSubstitution_one,
    CartesianMonoidalCategory.lift_fst_snd]

/-- Change tuple coordinates by a matrix unit at the parameter in the first factor.
The inverse keeps the same parameter and substitutes the inverse matrix. -/
@[no_expose]
def linearChangeIso (a : Mˣ) : S ⊗ D ≅ S ⊗ D where
  hom := keepParameter R k n S a.val
  inv := keepParameter R k n S a.inv
  hom_inv_id := by rw [keepParameter_comp, a.inv_val, keepParameter_one]
  inv_hom_id := by rw [keepParameter_comp, a.val_inv, keepParameter_one]

/-- The forward change of coordinates preserves the parameter. -/
@[reassoc (attr := simp)]
theorem linearChangeIso_hom_fst (matrix : Mˣ) :
    (linearChangeIso R k n S matrix).hom ≫ fst S D = fst S D :=
  CartesianMonoidalCategory.lift_fst (fst S D)
    (linearSubstitutionMap R k S (fun j i ↦ matrix.val j i))

/-- The inverse change of coordinates preserves the parameter. -/
@[reassoc (attr := simp)]
theorem linearChangeIso_inv_fst (matrix : Mˣ) :
    (linearChangeIso R k n S matrix).inv ≫ fst S D = fst S D :=
  CartesianMonoidalCategory.lift_fst (fst S D)
    (linearSubstitutionMap R k S (fun j i ↦ matrix.inv j i))

/-- The tuple component of the forward change is substitution by the original matrix. -/
@[reassoc (attr := simp)]
theorem linearChangeIso_hom_snd (matrix : Mˣ) :
    (linearChangeIso R k n S matrix).hom ≫ snd S D =
      linearSubstitutionMap R k S (fun j i ↦ matrix.val j i) :=
  CartesianMonoidalCategory.lift_snd _ _

/-- The tuple component of the inverse change is substitution by the inverse matrix. -/
@[reassoc (attr := simp)]
theorem linearChangeIso_inv_snd (matrix : Mˣ) :
    (linearChangeIso R k n S matrix).inv ≫ snd S D =
      linearSubstitutionMap R k S (fun j i ↦ matrix.inv j i) :=
  CartesianMonoidalCategory.lift_snd _ _

/-- The forward output coordinate reads the corresponding row of the original matrix. -/
@[reassoc]
theorem linearChangeIso_hom_coord (matrix : Mˣ) (j : Fin n) :
    (linearChangeIso R k n S matrix).hom ≫ snd S D ≫ coord R k n j =
      ∑ i, (fst S D ≫ matrix.val j i) * (snd S D ≫ coord R k n i) :=
  (linearChangeIso_hom_snd_assoc R k n S matrix (coord R k n j)).trans
    (linearSubstitution_coord R k (fun j i ↦ fst S D ≫ matrix.val j i) (snd S D) j)

/-- The inverse output coordinate reads the corresponding row of the inverse matrix. -/
@[reassoc]
theorem linearChangeIso_inv_coord (matrix : Mˣ) (j : Fin n) :
    (linearChangeIso R k n S matrix).inv ≫ snd S D ≫ coord R k n j =
      ∑ i, (fst S D ≫ matrix.inv j i) * (snd S D ≫ coord R k n i) :=
  (linearChangeIso_inv_snd_assoc R k n S matrix (coord R k n j)).trans
    (linearSubstitution_coord R k (fun j i ↦ fst S D ≫ matrix.inv j i) (snd S D) j)

end CategoryTheory.higherInfinitesimalsTuple
