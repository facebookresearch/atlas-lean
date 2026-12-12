/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.CommutingPolynomialInvariant

namespace MathlibExtTest.LinearAlgebra.CommutingPolynomialInvariant

open Module Polynomial

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  {S T : End R M} (h : Commute S T)

-- A commuting operator preserves the null space of a square.
example {x : M} (hx : (S ^ 2) x = 0) : (S ^ 2) (T x) = 0 := by
  have he : aeval S ((X : R[X]) ^ 2) = S ^ 2 := by rw [map_pow, aeval_X]
  have hk := (h.ker_range_aeval_mem_invtSubmodule ((X : R[X]) ^ 2)).1
  rw [he] at hk
  exact (T.mem_invtSubmodule_iff_forall_mem_of_mem.mp hk) x hx

-- For a general polynomial, invariance of the range supplies a new preimage.
example (p : R[X]) (x : M) : ∃ y, aeval S p y = T (aeval S p x) := by
  have hr := (h.ker_range_aeval_mem_invtSubmodule p).2
  exact (T.mem_invtSubmodule_iff_forall_mem_of_mem.mp hr) _ ⟨x, rfl⟩

end MathlibExtTest.LinearAlgebra.CommutingPolynomialInvariant
