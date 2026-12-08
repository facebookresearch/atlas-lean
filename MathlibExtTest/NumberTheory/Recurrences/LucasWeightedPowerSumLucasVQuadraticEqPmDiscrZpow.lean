/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasWeightedPowerSumLucasVQuadraticEqPmDiscrZpow
import Mathlib.Tactic.NormNum

/-!
# Tests for the quadratic equation in the companion Lucas sequence

Exercises the negative and positive signs for the Fibonacci parameters, the solution with
first parameter five, and exclusion of the positive first parameter two.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasWeightedPowerSumLucasVQuadraticEqPmDiscrZpow

open MetaMathlibExt

private def fiveParams : LucasSequenceParams := ⟨5, -1, by decide⟩

private def twoParams : LucasSequenceParams := ⟨2, -1, by decide⟩

example {k : ℕ} (hk : 0 < k)
    (h : (k : ℚ) ^ 2 - k - 1 = -(1 : ℚ)) : k = 1 := by
  have hc := lucasV_quadratic_eq_pm_discr_zpow fibonacciLucasParams rfl
    (p := 1) (q := 1) (by decide) (by decide) (by decide) hk
    (Or.inr (by simpa [lucasV, fibonacciLucasParams, sub_eq_add_neg,
      show (1 : ℚ) + -2 = -1 by norm_num] using h))
  rcases hc with ⟨_, _, hk₁, _⟩ | ⟨_, _, hk₂, _⟩ | ⟨_, _, _, hx₅⟩
  · exact hk₁
  · subst k
    norm_num at h
  · norm_num [fibonacciLucasParams] at hx₅

example {k : ℕ} (hk : 0 < k)
    (h : (k : ℚ) ^ 2 - k - 1 = (1 : ℚ)) : k = 2 := by
  have hc := lucasV_quadratic_eq_pm_discr_zpow fibonacciLucasParams rfl
    (p := 1) (q := 1) (by decide) (by decide) (by decide) hk
    (Or.inl (by simpa [lucasV, fibonacciLucasParams, sub_eq_add_neg,
      show (1 : ℚ) + -2 = -1 by norm_num] using h))
  rcases hc with ⟨_, _, hk₁, _⟩ | ⟨_, _, hk₂, _⟩ | ⟨_, _, _, hx₅⟩
  · subst k
    norm_num at h
  · exact hk₂
  · norm_num [fibonacciLucasParams] at hx₅

example {k : ℕ} (hk : 0 < k)
    (h : 5 * (k : ℚ) ^ 2 + 3 * k - 1 = (25 : ℚ)) : k = 2 := by
  have hc := lucasV_quadratic_eq_pm_discr_zpow fiveParams rfl
    (p := 1) (q := 1) (by decide) (by decide) (by decide) hk
    (Or.inl (by simpa [lucasV, fiveParams, show (5 : ℚ) - 2 = 3 by norm_num,
      show (5 : ℚ) ^ 2 = 25 by norm_num] using h))
  simpa [fiveParams] using hc

example {p q k : ℕ} (hp : Odd p) (hq : 0 < q) (hk : 0 < k) :
    ¬ (let V : ℚ := lucasV twoParams p
      let D : ℚ := (twoParams.p : ℚ) ^ 2 + 4
      V * k ^ 2 + (V - 2) * k - 1 = D ^ ((p : ℤ) - q) * V ^ 2 ∨
        V * k ^ 2 + (V - 2) * k - 1 = -(D ^ ((p : ℤ) - q) * V ^ 2)) := by
  intro h
  have hc := lucasV_quadratic_eq_pm_discr_zpow twoParams rfl (by decide) hp hq hk h
  norm_num [twoParams] at hc

end MathlibExtTest.NumberTheory.Recurrences.LucasWeightedPowerSumLucasVQuadraticEqPmDiscrZpow
