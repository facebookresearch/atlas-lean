/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.KnuthBinomialOrdinaryPowers

/-! # A quadratic specialization of the ordinary-power binomial transform -/

open Finset MetaMathlibExt

example (v : ℝ) (hv : -1 < v) :
    (1 / 4 : ℂ) * gammaBinom (4 + v) ((4 + v) / 2) * (gammaBinom (2 + v) (v / 2))⁻¹ =
      (gammaBinom (v / 2) (v / 2))⁻¹ + (2 : ℂ) / 4 * (gammaBinom ((2 + v) / 2) (v / 2))⁻¹ := by
  let g (j : ℕ) : ℂ := if j = 1 then 2 else 1
  have hi : Icc (0 : ℕ) 2 = {0, 1, 2} := by decide
  have h := sum_gammaBinom_of_poly_identity 2 2 0 2 (fun _ => 1) g
    (by intro z; norm_num [hi, g, Finset.sum_insert]; ring) v hv
  rw [Icc_self, sum_singleton, show Icc ((0+1)/2 : ℕ) (2/2) = {0, 1} by decide] at h
  norm_num [g, Finset.sum_insert, Nat.choose] at h ⊢
  linear_combination h
