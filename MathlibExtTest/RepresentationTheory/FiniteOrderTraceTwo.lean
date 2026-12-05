/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.FiniteOrderTraceTwo

/-- A `2 × 2` involution over `ℚ` with trace `2` is the identity. -/
example {M : Matrix (Fin 2) (Fin 2) ℚ} (hM : M ^ 2 = 1) (htr : M.trace = 2) : M = 1 :=
  Matrix.eq_one_of_pow_eq_one_of_trace_eq_two (by norm_num) hM htr
