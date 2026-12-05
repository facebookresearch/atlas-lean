/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Abelian.Ext.GradedRing
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.DirectSum.Algebra

/-!
# Scalar algebras on the native graded self Ext ring

Native Ext already has scalar modules in a linear abelian category, in its actual
Ext carrier universe. The native composition laws give GAlgebra data on the native
DirectSum ring. The scalar algebra map is represented by the scalar identity in
degree zero. No second Ext module or transported product is defined.
-/

noncomputable section

universe u v w uR

open CategoryTheory

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable (R : Type uR) [CommRing R] [Linear R C]

/-- Native self Ext forms graded R-algebra data through its existing scalar modules
and native composition, in its original carrier universe. -/
noncomputable instance instGAlgebra (X : C) :
    DirectSum.GAlgebra R (fun n : ℕ => Ext.{w} X X n) where
  toFun := AddMonoidHom.mk' (fun r : R => r • mk₀ (𝟙 X))
    (fun r s => add_smul r s _)
  map_one := by simp
  map_mul r s := by
    change GradedMonoid.mk 0 ((r * s) • mk₀ (𝟙 X)) = GradedMonoid.mk (0 + 0)
      ((s • mk₀ (𝟙 X)).comp (r • mk₀ (𝟙 X)) (zero_add 0))
    congr 1
    rw [comp_smul, comp_mk₀_id, smul_smul]
  commutes r x := by
    rcases x with ⟨i, α⟩
    change GradedMonoid.mk (0 + i)
      (α.comp (r • mk₀ (𝟙 X)) (add_comm i 0)) =
      GradedMonoid.mk (i + 0) ((r • mk₀ (𝟙 X)).comp α (add_comm 0 i))
    have h : α.comp (r • mk₀ (𝟙 X)) (add_zero i) =
        (r • mk₀ (𝟙 X)).comp α (zero_add i) := by
      rw [comp_smul, smul_comp, comp_mk₀_id, mk₀_id_comp]
    simpa only [zero_add, add_zero] using
      congrArg (GradedMonoid.mk (A := fun n : ℕ => Ext.{w} X X n) i) h
  smul_def r x := by
    rcases x with ⟨i, α⟩
    change GradedMonoid.mk i (r • α) = GradedMonoid.mk (0 + i)
      (α.comp (r • mk₀ (𝟙 X)) (add_comm i 0))
    have h : r • α = α.comp (r • mk₀ (𝟙 X)) (add_zero i) := by
      rw [comp_smul, comp_mk₀_id]
    simpa only [zero_add] using
      congrArg (GradedMonoid.mk (A := fun n : ℕ => Ext.{w} X X n) i) h

/-- The scalar algebra map is computed by the native scalar identity class in
degree zero, with the existing Ext module structure. -/
theorem graded_algebraMap (X : C) (r : R) :
    algebraMap R (⨁ n : ℕ, Ext.{w} X X n) r =
      DirectSum.of (fun n : ℕ => Ext.{w} X X n) 0 (r • mk₀ (𝟙 X)) := rfl

end CategoryTheory.Abelian.Ext
