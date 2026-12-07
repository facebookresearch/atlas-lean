/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.KnuthGammaBernstein
import Mathlib.Tactic.NormNum

/-! # Exact regressions for Adegoke's Simons identity -/

open Finset MetaMathlibExt

private noncomputable def leftSum (v : ℂ) : ℂ :=
  ∑ k ∈ range (2 + 1),
    (-1) ^ (2 - k) * ((2 : ℕ).choose k : ℂ) / 2 ^ k * ((2 + k).choose k : ℂ) *
      gammaBinom (2 * k + v) ((2 * k + v) / 2) * (gammaBinom (k + v) (v / 2))⁻¹

-- Degree two exercises the last even term and a nonzero alternating term.
example : leftSum 0 = 4 := by
  have h := simons_sum_gammaBinom 2 0 (by norm_num)
  rw [Complex.ofReal_zero] at h
  change leftSum 0 = _ at h
  rw [h]
  norm_num [sum_range_succ, Nat.choose, gammaBinom, Nat.factorial]

-- A nonzero parameter also exercises the reciprocal Gamma-binomial weight.
example : leftSum 2 = 5 / 2 := by
  have h := simons_sum_gammaBinom 2 2 (by norm_num)
  rw [Complex.ofReal_ofNat] at h
  change leftSum 2 = _ at h
  rw [h]
  norm_num [sum_range_succ, Nat.choose, gammaBinom, Nat.factorial]

-- Evaluate the alternating side directly with factorials, without the identity.
example : leftSum 2 = 5 / 2 := by
  norm_num [leftSum, sum_range_succ, Nat.choose, gammaBinom, Nat.factorial]
