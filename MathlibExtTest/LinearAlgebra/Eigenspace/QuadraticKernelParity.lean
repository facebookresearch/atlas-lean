/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Eigenspace.QuadraticKernelParity
import Mathlib.Tactic.NormNum

open Module

namespace MathlibExtTest.LinearAlgebra.Eigenspace.QuadraticKernelParity

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

-- The quadratic X² + 1 has negative discriminant, with no restriction on the operator.
example (T : End ℝ V) : Even (finrank ℝ (LinearMap.ker (T ^ 2 + 1))) := by
  have h := T.even_finrank_ker_quadratic_of_discrim_neg 0 1 (by norm_num)
  rwa [zero_smul, add_zero, one_smul] at h

-- If the quadratic annihilates the operator, the parity conclusion is about the whole space.
example (T : End ℝ V) (hT : T ^ 2 + T + 1 = 0) : Even (finrank ℝ V) := by
  have h := T.even_finrank_ker_quadratic_of_discrim_neg 1 1 (by norm_num)
  rwa [one_smul, one_smul, hT, LinearMap.ker_zero, finrank_top] at h

end MathlibExtTest.LinearAlgebra.Eigenspace.QuadraticKernelParity
