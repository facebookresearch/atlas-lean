/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationLocalization
public import Mathlib.RingTheory.Ideal.Maps

/-!
# The kernel of tensor evaluation with localization coefficients

A fraction tensor evaluates to zero everywhere when each value of its numerator is
annihilated by some denominator. The tensor itself is zero when a single denominator
annihilates the entire numerator function. These conditions need not agree.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Subalgebra

variable {R X A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  (S : Subalgebra R (X → R)) (D : Submonoid R) [IsLocalization D A]

/-- A numerator tensored with an inverse denominator belongs to the kernel of simultaneous
evaluation exactly when each numerator value is annihilated by some denominator. -/
theorem tmul_mk'_one_mem_ker_tensorEvalPi_iff (s : S) (d : D) :
    s ⊗ₜ[R] IsLocalization.mk' A 1 d ∈ RingHom.ker (S.tensorEvalPi A) ↔
      ∀ x, ∃ c : D, (c : R) * s.val x = 0 := by
  rw [RingHom.mem_ker]
  change S.tensorEvalPi A (s ⊗ₜ[R] IsLocalization.mk' A 1 d) = 0 ↔ _
  rw [funext_iff]
  simp only [S.tensorEvalPi_tmul_mk'_one D, Pi.zero_apply, IsLocalization.mk'_eq_zero_iff]

/-- A numerator tensored with an inverse denominator is zero exactly when one denominator
annihilates the numerator in the original function subalgebra. -/
theorem tmul_mk'_one_eq_zero_iff (s : S) (d : D) :
    s ⊗ₜ[R] IsLocalization.mk' A 1 d = 0 ↔ ∃ c : D, algebraMap R S c * s = 0 := by
  rw [IsLocalization.tmul_mk' A D, map_one, one_mul, IsLocalization.mk'_eq_zero_iff]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨r, hr, hrc⟩ := c.property
    exact ⟨⟨r, hr⟩, by rw [hrc]; exact hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨⟨algebraMap R S c, Algebra.mem_algebraMapSubmonoid_of_mem c⟩, hc⟩

end Subalgebra
