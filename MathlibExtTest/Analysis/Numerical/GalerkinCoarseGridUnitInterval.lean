/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.GalerkinCoarseGridUnitInterval

/-!
# Tests for the Galerkin coarse-grid operator on the unit interval

The identity is specialized to the smallest grid, `N = 4` fine intervals of length `1/4`.
-/

namespace MathlibExtTest.Analysis.Numerical.GalerkinCoarseGridUnitInterval

open Matrix

example :
    fullWeighting1D 1 * dirichletMatrix1D 3 (1 / (2 * ((1 : ℕ) + 1 : ℝ))) *
        linearProlongation1D 1 =
      dirichletMatrix1D 1 (2 * (1 / (2 * ((1 : ℕ) + 1 : ℝ)))) :=
  fullWeighting1D_mul_dirichletMatrix1D_unitInterval 1 le_rfl

end MathlibExtTest.Analysis.Numerical.GalerkinCoarseGridUnitInterval
