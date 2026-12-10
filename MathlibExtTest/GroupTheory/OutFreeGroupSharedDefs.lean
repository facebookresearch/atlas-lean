/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.OutFreeGroupSharedDefs

namespace MathlibExt.GroupTheory.OutFreeGroupShared

/-- `Out(F_n)` is a group. -/
example (n : ℕ) : Group (OutFreeGroup n) := inferInstance

/-- The identity automorphism maps to the identity of `Out(F_2)`. -/
example : (QuotientGroup.mk (1 : MulAut (FreeGroup (Fin 2))) : OutFreeGroup 2) = 1 := rfl

/-- An inner automorphism (conjugation by a generator) is trivial in `Out(F_2)`. -/
example :
    (QuotientGroup.mk (MulAut.conj (FreeGroup.of (0 : Fin 2))) : OutFreeGroup 2) = 1 :=
  (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨_, rfl⟩)

/-- Every inner automorphism is trivial in `Out(F_n)`. -/
example (n : ℕ) (g : FreeGroup (Fin n)) :
    (QuotientGroup.mk (MulAut.conj g) : OutFreeGroup n) = 1 :=
  (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨g, rfl⟩)

/-- Automorphisms that differ by an inner automorphism have the same class. -/
example (n : ℕ) (φ : MulAut (FreeGroup (Fin n))) (g : FreeGroup (Fin n)) :
    (QuotientGroup.mk (φ * MulAut.conj g) : OutFreeGroup n) = QuotientGroup.mk φ := by
  have h : (QuotientGroup.mk (MulAut.conj g) : OutFreeGroup n) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨g, rfl⟩)
  rw [QuotientGroup.mk_mul, h, mul_one]

end MathlibExt.GroupTheory.OutFreeGroupShared
