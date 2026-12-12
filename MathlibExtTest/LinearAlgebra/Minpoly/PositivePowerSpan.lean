/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Minpoly.PositivePowerSpan

open Module Submodule

namespace MathlibExtTest.LinearAlgebra.Minpoly.PositivePowerSpan

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (T : End K V)

-- In the invertible case, extract coefficients indexed by the positive exponents up to dimension.
example (hT : IsUnit T) : ∃ c : Fin (finrank K V) → K,
    ∑ i, c i • T ^ ((i : ℕ) + 1) = 1 := by
  exact (mem_span_range_iff_exists_fun K).mp (T.isUnit_iff_one_mem_span_positive_powers.mp hT)

-- A nonzero kernel vector obstructs every such representation of the identity.
example (x : V) (hx : x ≠ 0) (hTx : T x = 0) :
    (1 : End K V) ∉ span K (Set.range fun i : Fin (finrank K V) ↦ T ^ ((i : ℕ) + 1)) := by
  intro h
  have hi := ((End.isUnit_iff T).mp (T.isUnit_iff_one_mem_span_positive_powers.mpr h)).1
  exact hx (hi (hTx.trans T.map_zero.symm))

end MathlibExtTest.LinearAlgebra.Minpoly.PositivePowerSpan
