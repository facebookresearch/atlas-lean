/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OffDiagonalParityQuadrature
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (a : Finset (Fin 4) → ℝ) (nn : ∀ S, 0 ≤ a S) :=
  (off_diagonal_parity_quadrature 4 a (1/3) (by norm_num) (by norm_num)).2 nn
