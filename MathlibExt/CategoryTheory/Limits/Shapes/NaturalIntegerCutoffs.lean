/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Data.Int.Basic
meta import Lean.Elab.Tactic.Omega

/-!
# Natural cofinal cutoffs in the reversed integer order

The natural cutoff inclusion has right adjoint the nonnegative integer part.
Native adjunction cofinality therefore restricts an actual integer-indexed
limiting cone to its natural cutoffs without changing the original point.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.Limits

/-- The original natural cutoff is the same integer in the reversed integer order. -/
def naturalIntegerCutoffs : ℕᵒᵖ ⥤ OrderDual ℤ where
  obj n := Int.ofNat (unop n)
  map {n m} f := homOfLE (by
    have h := leOfHom f.unop
    change (Int.ofNat (unop m) : ℤ) ≤ Int.ofNat (unop n)
    omega)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The right adjoint retains the actual nonnegative part of an integer cutoff. -/
def integerNaturalCutoffs : OrderDual ℤ ⥤ ℕᵒᵖ where
  obj z := op ((z : ℤ).toNat)
  map {z w} f := (homOfLE (by
    have h := leOfHom f
    change (w : ℤ) ≤ (z : ℤ) at h
    change (w : ℤ).toNat ≤ (z : ℤ).toNat
    omega)).op
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The actual unit/counit inequalities give the native cutoff adjunction. -/
def naturalIntegerCutoffsAdjunction : naturalIntegerCutoffs ⊣ integerNaturalCutoffs where
  unit :=
    { app := fun n => 𝟙 n
      naturality := fun _ _ _ => Subsingleton.elim _ _ }
  counit :=
    { app := fun z => homOfLE (by
        change (z : ℤ) ≤ Int.ofNat ((z : ℤ).toNat)
        omega)
      naturality := fun _ _ _ => Subsingleton.elim _ _ }
  left_triangle_components _ := Subsingleton.elim _ _
  right_triangle_components _ := Subsingleton.elim _ _

/-- Native adjunction cofinality makes natural cutoffs initial in the reversed integer order. -/
instance naturalIntegerCutoffs_initial : naturalIntegerCutoffs.Initial :=
  Functor.initial_of_adjunction naturalIntegerCutoffsAdjunction

end CategoryTheory.Limits
