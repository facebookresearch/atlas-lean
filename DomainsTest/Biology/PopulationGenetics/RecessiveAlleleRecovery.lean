/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.RecessiveAlleleRecovery
import Mathlib.Tactic.NormNum

/-!
# Tests for the recessive-allele exponents
-/

open Domains.Biology.PopulationGenetics.RecessiveAlleleRecovery

-- Death rates at `D = 1`, `Δ = 1/4`: `a` dies fastest, `B` slowest, so a swap of `D + Δ` and
-- `D − Δ` is detected.
example : deathRate 1 (1 / 4) .a = 5 / 4 ∧ deathRate 1 (1 / 4) .A = 1 ∧
    deathRate 1 (1 / 4) .B = 3 / 4 := by
  simp [deathRate]; norm_num

-- Monomorphic equilibria at `f = 3`, `D = 1`, `Δ = 1/4`, `c = 2`: `(3 − 5/4)/2 = 7/8`,
-- `(3 − 1)/2 = 1` and `(3 − 3/4)/2 = 9/8`.
example : monoEq 3 1 (1 / 4) 2 .a = 7 / 8 ∧ monoEq 3 1 (1 / 4) 2 .A = 1 ∧
    monoEq 3 1 (1 / 4) 2 .B = 9 / 8 := by
  simp [monoEq, deathRate]; norm_num

example : 0 < monoEq 3 1 (1 / 4) 2 .a ∧ monoEq 3 1 (1 / 4) 2 .a < monoEq 3 1 (1 / 4) 2 .A ∧
    monoEq 3 1 (1 / 4) 2 .A < monoEq 3 1 (1 / 4) 2 .B :=
  monoEq_pos_ordered (by norm_num) (by norm_num) (by norm_num)

-- At `Δ = 1/2` the proof's exponent is `1 + (1/2)/(1/2) = 2`, while the printed one is
-- `1 + (1/2)/(3/2) = 4/3`.
example : (1 : ℝ) + (1 / 2) / (1 - 1 / 2) = 2 ∧ (1 : ℝ) + (1 / 2) / (1 + 1 / 2) = 4 / 3 := by
  norm_num

example : (1 : ℝ) + (1 / 2) / (1 + 1 / 2) < 1 + (1 / 2) / (1 - 1 / 2) :=
  printed_exponent_lt (by norm_num) (by norm_num)

-- The erosion identity at `ε = 1/4`, `Δ = 1/2`: `t = (1/4)^(−2) = 16` and
-- `(1/4) · 16^(−1/2) = 1/16 = (1/4)^2`.
example : (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ (-(1 / (1 - 1 / 2) : ℝ))) ^ (-(1 / 2 : ℝ)) =
    (1 / 4 : ℝ) ^ (1 + (1 / 2) / (1 - 1 / 2) : ℝ) :=
  erosion_exponent (by norm_num) (by norm_num)

-- The bracket ends at `η n̄ = 2`, `Δ = 1/2`, `ε = 1/2`: exponents `−1/(5/2) = −2/5` and
-- `−1/1 = −1`, strictly ordered.
example : (1 / 2 : ℝ) ^ (-(1 / (1 + 2 * 1 - 1 / 2)) : ℝ) <
    (1 / 2 : ℝ) ^ (-(1 / (1 + 2 * 1 / 4 - 1 / 2)) : ℝ) :=
  bracket_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- The threshold `η > 4Δ/n̄` at `Δ = 1/4`, `n̄ = 2`: it is `η > 1/2`.
example : 0 < (1 : ℝ) * 2 / 4 - 1 / 4 :=
  (growth_threshold_iff (η := 1) (n := 2) (Δ := 1 / 4) (by norm_num)).mpr (by norm_num)

example : ¬ (0 < (1 / 4 : ℝ) * 2 / 4 - 1 / 4) := fun h => by
  have := (growth_threshold_iff (η := 1 / 4) (n := 2) (Δ := 1 / 4) (by norm_num)).mp h
  norm_num at this
