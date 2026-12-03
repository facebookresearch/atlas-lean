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

/-! # A quartic specialization of the ordinary-power binomial transform -/

open Finset MetaMathlibExt

-- The nonzero odd coefficients disappear. The surviving quartic term carries choose(4, 2) = 6.
example (v : ℝ) (hv : -1 < v) :
    (1 / 16 : ℂ) * gammaBinom (8 + v) ((8 + v) / 2) * (gammaBinom (4 + v) (v / 2))⁻¹ =
      (gammaBinom (v / 2) (v / 2))⁻¹ + 3 * (gammaBinom ((2 + v) / 2) (v / 2))⁻¹ +
        (3 / 8 : ℂ) * (gammaBinom ((4 + v) / 2) (v / 2))⁻¹ := by
  let g (j : ℕ) : ℂ := if j = 1 ∨ j = 3 then 4 else if j = 2 then 6 else 1
  have h04 : Icc (0 : ℕ) 4 = {0, 1, 2, 3, 4} := by decide
  have h02 : Icc (0 : ℕ) 2 = {0, 1, 2} := by decide
  have h := sum_gammaBinom_of_poly_identity 4 4 0 4 (fun _ => 1) g
    (by intro z; norm_num [h04, g, Finset.sum_insert]; ring) v hv
  rw [Icc_self, sum_singleton, show Icc ((0 + 1) / 2 : ℕ) (4 / 2) = {0, 1, 2} from h02] at h
  norm_num [g, Finset.sum_insert, Nat.choose] at h ⊢
  linear_combination h
