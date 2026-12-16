/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CountNotableCoordinates

open BooleanCube Finset
open scoped BigOperators

-- At unit noise the stable influence only retains singleton coefficients.
example {n : ℕ} (f : BoolCube n → ℝ) (h : boolVariance f ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ((univ.filter fun i => ε ≤ ∑ S : Finset (Fin n) with i ∈ S,
      (0 : ℝ) ^ (S.card - 1) * boolFourierCoeff n f S ^ 2).card : ℝ) ≤ 1 / ε := by
  simpa using notable_coordinates_bound f h (δ := 1) zero_lt_one le_rfl he
