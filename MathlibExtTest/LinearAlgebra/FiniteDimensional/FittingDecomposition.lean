/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.FiniteDimensional.FittingDecomposition
public import Mathlib.LinearAlgebra.Projection

namespace MathlibExtTest.LinearAlgebra.FiniteDimensional.FittingDecomposition

open Module LinearMap

-- The two components in the decomposition are determined by their sum.
example {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : End K V) (v : V) :
    ∃! p : ker (T ^ finrank K V) × range (T ^ finrank K V), (p.1 : V) + p.2 = v :=
  Submodule.existsUnique_add_of_isCompl_prod T.isCompl_ker_pow_finrank_range_pow_finrank v

private def shift : End ℚ (ℚ × ℚ) := (inl ℚ ℚ ℚ).comp (snd ℚ ℚ ℚ)

-- For the shift (x, y) ↦ (y, 0), the first kernel and image contain (1, 0) in common.
-- The dimension exponent, two, does give a decomposition.
example : ¬ Disjoint (ker shift) (range shift) ∧ IsCompl (ker (shift ^ 2)) (range (shift ^ 2)) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have he := Submodule.disjoint_def.mp h (1, 0) (by rfl) ⟨(0, 1), rfl⟩
    exact one_ne_zero (congrArg Prod.fst he)
  · simpa [Module.finrank_prod] using shift.isCompl_ker_pow_finrank_range_pow_finrank

end MathlibExtTest.LinearAlgebra.FiniteDimensional.FittingDecomposition
