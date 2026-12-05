/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Algebra.Homology.HomotopyCategory.HomComplexGradedRing
import MathlibExt.Algebra.Homology.HomotopyCategory.HomComplexProductLinear
import Mathlib.Algebra.DirectSum.Algebra

/-!
# Scalar algebras on the native graded cohomology ring

In an R-linear preadditive category over a commutative ring, the native scalar modules
on cohomology classes and the independently descended product give native GAlgebra
data. The algebra map is the scalar multiple of the actual identity cocycle in degree
zero. The carrier and scalar modules are the existing native ones.
-/

noncomputable section

universe u v uR

open CategoryTheory

namespace CochainComplex.HomComplex.CohomologyClass

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable (R : Type uR) [CommRing R] [Linear R C]

/-- The native integer-graded cohomology ring is an R-algebra using its actual
scalar modules and identity class; no Ext transport defines either operation. -/
noncomputable instance instGAlgebra (K : CochainComplex C ℤ) :
    DirectSum.GAlgebra R (fun n : ℤ => CohomologyClass K K n) where
  toFun := AddMonoidHom.mk' (fun r : R => r • mk (Cocycle.ofHom (𝟙 K)))
    (fun r s => add_smul r s _)
  map_one := by simp
  map_mul r s := by
    change GradedMonoid.mk 0 ((r * s) • mk (Cocycle.ofHom (𝟙 K))) =
      GradedMonoid.mk (0 + 0)
        ((s • mk (Cocycle.ofHom (𝟙 K))).comp
          (r • mk (Cocycle.ofHom (𝟙 K))) (zero_add 0))
    congr 1
    rw [comp_smul, comp_mk_id, smul_smul]
  commutes r x := by
    rcases x with ⟨i, α⟩
    change GradedMonoid.mk (0 + i)
      (α.comp (r • mk (Cocycle.ofHom (𝟙 K))) (add_comm i 0)) =
      GradedMonoid.mk (i + 0)
        ((r • mk (Cocycle.ofHom (𝟙 K))).comp α (add_comm 0 i))
    have h : α.comp (r • mk (Cocycle.ofHom (𝟙 K))) (add_zero i) =
        (r • mk (Cocycle.ofHom (𝟙 K))).comp α (zero_add i) := by
      rw [comp_smul, smul_comp, comp_mk_id, mk_id_comp]
    simpa only [zero_add, add_zero] using
      congrArg (GradedMonoid.mk (A := fun n : ℤ => CohomologyClass K K n) i) h
  smul_def r x := by
    rcases x with ⟨i, α⟩
    change GradedMonoid.mk i (r • α) = GradedMonoid.mk (0 + i)
      (α.comp (r • mk (Cocycle.ofHom (𝟙 K))) (add_comm i 0))
    have h : r • α = α.comp (r • mk (Cocycle.ofHom (𝟙 K))) (add_zero i) := by
      rw [comp_smul, comp_mk_id]
    simpa only [zero_add] using
      congrArg (GradedMonoid.mk (A := fun n : ℤ => CohomologyClass K K n) i) h

/-- The scalar algebra map is computed by the actual scalar identity cocycle in
native grade zero. -/
theorem graded_algebraMap (K : CochainComplex C ℤ) (r : R) :
    algebraMap R (⨁ n : ℤ, CohomologyClass K K n) r =
      DirectSum.of (fun n : ℤ => CohomologyClass K K n) 0
        (r • mk (Cocycle.ofHom (𝟙 K))) := rfl

end CochainComplex.HomComplex.CohomologyClass
