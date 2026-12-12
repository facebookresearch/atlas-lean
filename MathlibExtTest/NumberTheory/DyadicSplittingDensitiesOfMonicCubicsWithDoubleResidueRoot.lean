/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DyadicSplittingDensitiesOfMonicCubicsWithDoubleResidueRoot

open MetaMathlibExt

example (s c : ℤ_[2]) (h : s ^ 2 - c ≠ 0) (C : PadicInt.toZMod c = 0) :
    (∃ x : ℚ_[2], x ^ 2 + 2 * (s : ℚ_[2]) * x + (c : ℚ_[2]) = 0) ↔
      Even (s ^ 2 - c).valuation ∧ PadicInt.toZModPow 3 (PadicInt.unitCoeff h).val = 1 :=
  ((dyadic_cubic_coordinates_and_quadratic_types.2 1 s c (map_one _) C).2.2 h).1
