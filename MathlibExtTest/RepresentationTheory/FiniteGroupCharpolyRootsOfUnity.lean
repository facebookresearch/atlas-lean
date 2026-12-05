/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.FiniteGroupCharpolyRootsOfUnity

open Polynomial

/-- An eigenvalue of an involution over `ℚ` squares to `1`. -/
example {M : Matrix (Fin 2) (Fin 2) ℚ} (hM : M ^ 2 = 1) {μ : ℚ} (hμ : M.charpoly.IsRoot μ) :
    μ ^ 2 = 1 :=
  Matrix.pow_eq_one_of_isRoot_charpoly hM hμ
