/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Sequential.KrichevskyTrofimov

/-!
# Tests for the Krichevsky–Trofimov mass

Small values, the consistency relation at $(0, 0)$, equality in the bound at $n = 1$, and the
bound at $s = f = 1$, $p = 1/2$.
-/

@[expose] public section

open MathlibExt.Probability.Statistics

/-- One success: $\mathrm{kt}(1, 0) = 1/2$. -/
example : ktMass 1 0 = 1 / 2 := by
  norm_num [ktMass]

/-- One success and one failure: $\mathrm{kt}(1, 1) = 1/8$. -/
example : ktMass 1 1 = 1 / 8 := by
  norm_num [ktMass, Nat.factorial]

/-- The consistency relation at $(0, 0)$: $\mathrm{kt}(1, 0) + \mathrm{kt}(0, 1) = 1$. -/
example : ktMass 1 0 + ktMass 0 1 = 1 := by
  simpa [ktMass_zero_zero] using ktMass_succ_add 0 0

/-- Equality in the bound at $n = 1$: with $p = 1$ and one success both sides equal $1$. -/
example : (1 : ℝ) ^ 1 * (1 - 1) ^ 0 = 2 * Real.sqrt ((1 + 0 : ℕ) : ℝ) * ktMass 1 0 := by
  norm_num [ktMass]

/-- The bound at $s = f = 1$ and $p = 1/2$. -/
example : (1 / 2 : ℝ) ^ 1 * (1 - 1 / 2) ^ 1 ≤ 2 * Real.sqrt ((1 + 1 : ℕ) : ℝ) * ktMass 1 1 :=
  bernoulliLikelihood_le_ktMass (by norm_num) 1 1 (by norm_num)

#print axioms MathlibExt.Probability.Statistics.ktMass_zero_zero
#print axioms MathlibExt.Probability.Statistics.ktMass_pos
#print axioms MathlibExt.Probability.Statistics.ktMass_succ_add
#print axioms MathlibExt.Probability.Statistics.bernoulliLikelihood_le_ktMass
