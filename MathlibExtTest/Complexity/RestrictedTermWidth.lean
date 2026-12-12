/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RestrictedTermWidth

open MathlibExt.Complexity.RandomRestriction Finset
open scoped BigOperators

-- For one literal, survival with positive width requires a free literal.
example : let width := fun r : Fin 1 → Bool × Bool =>
      if ∃ i, r i = (false, false) then 0 else (univ.filter fun i => (r i).1).card
    (((univ.filter fun r => 1 ≤ width r).card : ℝ) / 4 ^ 1) ≤ (3 / 4 : ℝ) ^ 1 :=
  restricted_term_width_tail 1 1 (by decide)
