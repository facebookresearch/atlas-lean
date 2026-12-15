/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.RingTheory.DifferentialGraded.TensorPowers
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Lower cochain bounds of the original native tensor powers

A complex supported in cochain degrees at least a has its native n-fold
tensor power supported in degrees at least n*a. The empty power is the
original degree-zero tensor unit. At each successor, a tensor cell below
the summed bound has a zero factor. The bound a may be any integer.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CochainComplex

universe u
variable {R : Type u} [CommRing R]
variable [∀ X Y : GradedObject ℤ (ModuleCat.{u} R), GradedObject.HasTensor X Y]

/-- Every original native tensor power retains the sum of the input cochain lower bounds. -/
theorem tensorPowObj_isStrictlyGE
    (X : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) [X.IsStrictlyGE a] (n : ℕ) :
    (tensorPowObj X n).IsStrictlyGE ((n : ℤ) * a) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    change CochainComplex.IsStrictlyGE
      ((HomologicalComplex.single (ModuleCat.{u} R) (.up ℤ) 0).obj
        (𝟙_ (ModuleCat.{u} R))) 0
    infer_instance
  | succ n ih =>
    let _ : (tensorPowObj X n).IsStrictlyGE ((n : ℤ) * a) := ih
    change CochainComplex.IsStrictlyGE
      (HomologicalComplex.tensorObj (tensorPowObj X n) X) (((n + 1 : ℕ) : ℤ) * a)
    rw [isStrictlyGE_iff]
    intro k hk
    have hk' : k < (n : ℤ) * a + a := by
      simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hk
    apply (IsZero.iff_id_eq_zero _).mpr
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j hij
    change i + j = k at hij
    have hZero : IsZero ((tensorPowObj X n).X i ⊗ X.X j) := by
      by_cases hi : i < (n : ℤ) * a
      · exact (tensorRight (X.X j)).map_isZero
          ((tensorPowObj X n).isZero_of_isStrictlyGE ((n : ℤ) * a) i hi)
      · have hj : j < a := by omega
        exact (tensorLeft ((tensorPowObj X n).X i)).map_isZero
          (X.isZero_of_isStrictlyGE a j hj)
    exact hZero.eq_of_src _ _

end CochainComplex
