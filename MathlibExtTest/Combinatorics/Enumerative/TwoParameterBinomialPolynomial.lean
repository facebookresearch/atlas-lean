/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TwoParameterBinomialPolynomial
import Mathlib.Tactic.NormNum

open Finset MetaMathlibExt

-- For (n,u,v,x) = (2,2,0,3) the central gamma factors reduce to ordinary coefficients.
-- Evaluate the left and right expressions separately, without the polynomial identity.
example : gammaBinom 0 0 * ∑ k ∈ range 3, (-1 : ℂ) ^ (2 - k) * (Nat.choose 2 k : ℂ) /
    2 ^ (2 * k) * gammaBinom (2 * k + 2) ((2 * k + 2) / 2) *
      (gammaBinom ((2 * k + 2 + 0) / 2) 0)⁻¹ * (1 - 3) ^ (2 - k) = 61 / 4 := by
  simp only [sum_range_succ, sum_range_zero]
  norm_num [show gammaBinom 0 0 = 1 by simpa using gammaBinom_natCast 0 0,
    show gammaBinom 2 1 = 2 by simpa using gammaBinom_natCast 2 1,
    show gammaBinom 4 2 = 6 from gammaBinom_natCast 4 2,
    show gammaBinom 6 3 = 20 from gammaBinom_natCast 6 3,
    show gammaBinom 1 0 = 1 by simpa using gammaBinom_natCast 1 0,
    show gammaBinom 2 0 = 1 by simpa using gammaBinom_natCast 2 0,
    show gammaBinom 3 0 = 1 by simpa using gammaBinom_natCast 3 0]

example : gammaBinom 2 1 * ∑ k ∈ range 3, (-1 : ℂ) ^ k * (Nat.choose 2 k : ℂ) /
    2 ^ (2 * k) * gammaBinom (2 * k) ((2 * k) / 2) *
      (gammaBinom ((2 * k + 2 + 0) / 2) 1)⁻¹ * 3 ^ (2 - k) = 61 / 4 := by
  simp only [sum_range_succ, sum_range_zero]
  norm_num [show gammaBinom 0 0 = 1 by simpa using gammaBinom_natCast 0 0,
    show gammaBinom 2 1 = 2 by simpa using gammaBinom_natCast 2 1,
    show gammaBinom 4 2 = 6 from gammaBinom_natCast 4 2,
    show gammaBinom 1 1 = 1 by simpa using gammaBinom_natCast 1 1,
    show gammaBinom 3 1 = 3 by simpa using gammaBinom_natCast 3 1]
