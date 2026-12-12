/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AffineProbitQuadrantEquality
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (L : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (b : Fin 2 → ℝ) :=
  affine_probit_quadrant_equality L 1 b
