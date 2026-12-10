/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Sequential.KrichevskyTrofimov
public import MathlibExt.Probability.Statistics.Sequential.BinaryCountMass
import Mathlib.Tactic

/-!
# Tests for the Krichevsky–Trofimov mass

Small values, the Krichevsky–Trofimov mass as a sequential count mass, the consistency relation
at $(0, 0)$ and $(1, 1)$, equality in the bound at $n = 1$, the bound at an interior parameter,
and the bound at the endpoint $p = 0$.
-/

@[expose] public section

open MathlibExt.Probability.Statistics

namespace MathlibExtTest.Probability.Statistics.KrichevskyTrofimov

/-- One success: $\mathrm{kt}(1, 0) = 1/2$. -/
example : ktMass 1 0 = 1 / 2 := by
  norm_num [ktMass]

/-- One success and one failure: $\mathrm{kt}(1, 1) = 1/8$. -/
example : ktMass 1 1 = 1 / 8 := by
  norm_num [ktMass, Nat.factorial]

/-- Three successes and two failures: $\mathrm{kt}(3, 2) = (15/8)(3/4)/5! = 3/256$. -/
example : ktMass 3 2 = 3 / 256 := by
  norm_num [ktMass, Nat.factorial, Finset.prod_range_succ]

/-- `ktMass_zero_zero`, `ktMass_pos` and `ktMass_succ_add` make the Krichevsky–Trofimov mass a
sequential count mass. -/
theorem isSequentialCountMass_ktMass : IsSequentialCountMass ktMass :=
  ⟨ktMass_zero_zero, ktMass_pos, ktMass_succ_add⟩

/-- Hence every Krichevsky–Trofimov mass is at most one, here $\mathrm{kt}(3, 2) \le 1$. -/
example : ktMass 3 2 ≤ 1 := isSequentialCountMass_ktMass.le_one 3 2

/-- `ktMass_pos` at $(3, 2)$. -/
example : 0 < ktMass 3 2 := ktMass_pos 3 2

/-- The consistency relation at $(0, 0)$: $\mathrm{kt}(1, 0) + \mathrm{kt}(0, 1) = 1$. -/
example : ktMass 1 0 + ktMass 0 1 = 1 := by
  simpa [ktMass_zero_zero] using ktMass_succ_add 0 0

/-- The consistency relation at $(1, 1)$: $\mathrm{kt}(2, 1) + \mathrm{kt}(1, 2) = 1/8$. -/
example : ktMass 2 1 + ktMass 1 2 = 1 / 8 := by
  have h := ktMass_succ_add 1 1
  simp only [Nat.reduceAdd] at h
  rw [h]
  norm_num [ktMass, Nat.factorial]

/-- Sharpness at $n = 1$: with $p = 1$ and one success both sides of the bound equal $1$. -/
example : (1 : ℝ) ^ 1 * (1 - 1) ^ 0 = 2 * Real.sqrt ((1 + 0 : ℕ) : ℝ) * ktMass 1 0 := by
  norm_num [ktMass]

/-- `bernoulliLikelihood_le_ktMass` in that equality case. -/
example : (1 : ℝ) ^ 1 * (1 - 1) ^ 0 ≤ 2 * Real.sqrt ((1 + 0 : ℕ) : ℝ) * ktMass 1 0 :=
  bernoulliLikelihood_le_ktMass ⟨zero_le_one, le_rfl⟩ 1 0 (by norm_num)

/-- The bound at the interior parameter $p = 1/3$ for one success and two failures. -/
example : (1 / 3 : ℝ) ^ 1 * (1 - 1 / 3) ^ 2 ≤ 2 * Real.sqrt ((1 + 2 : ℕ) : ℝ) * ktMass 1 2 :=
  bernoulliLikelihood_le_ktMass ⟨by norm_num, by norm_num⟩ 1 2 (by norm_num)

/-- The bound at the endpoint $p = 0$ for two failures, whose likelihood is $1$: with
$\mathrm{kt}(0, 2) = 3/8$ it gives $1 \le 3\sqrt 2/4$. -/
example : (1 : ℝ) ≤ 3 * Real.sqrt 2 / 4 := by
  have h := bernoulliLikelihood_le_ktMass (p := 0) ⟨le_rfl, zero_le_one⟩ 0 2 (by norm_num)
  have hk : ktMass 0 2 = 3 / 8 := by
    norm_num [ktMass, Nat.factorial, Finset.prod_range_succ]
  rw [hk] at h
  norm_num at h
  linarith

end MathlibExtTest.Probability.Statistics.KrichevskyTrofimov

#print axioms MathlibExt.Probability.Statistics.ktMass_zero_zero
#print axioms MathlibExt.Probability.Statistics.ktMass_pos
#print axioms MathlibExt.Probability.Statistics.ktMass_succ_add
#print axioms MathlibExt.Probability.Statistics.bernoulliLikelihood_le_ktMass
