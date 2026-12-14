/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-!
# Failure of uniform distribution of the logarithms of the positive integers

## References

* H. L. Montgomery, [*Limiting Distributions*](https://public.websites.umich.edu/~hlm/math775/ch16.pdf#page=5),
  §16.1.1, Exercise 4(d), p. 557.
-/

open Filter Topology Finset

namespace Real

/-- **Logarithms are not uniformly distributed modulo one.** The fractional parts of
$\log 1,\log 2,\ldots$ do not have the interval frequencies of the uniform distribution on
$[0,1)$.

Source: H. L. Montgomery, [*Limiting Distributions*](https://public.websites.umich.edu/~hlm/math775/ch16.pdf#page=5),
§16.1.1, Exercise 4(d), p. 557. -/
public theorem log_nat_not_uniformly_distributed :
    ¬∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → Tendsto (fun N : ℕ ↦
      ((range N).filter fun n ↦ a ≤ Int.fract (log (n + 1 : ℕ)) ∧
        Int.fract (log (n + 1 : ℕ)) < b).card /
        (N : ℝ)) atTop (𝓝 (b - a)) := by
  intro hall
  let P (n : ℕ) := (3 / 4 : ℝ) ≤ Int.fract (log (n + 1 : ℕ)) ∧ Int.fract (log (n + 1 : ℕ)) < 1
  let S (N : ℕ) := (range N).filter P
  have h := hall (3 / 4) 1 (by norm_num) (by norm_num) le_rfl
  obtain ⟨N₀, hN⟩ := Metric.tendsto_atTop.mp h (1 / 100) (by norm_num)
  let k := 4 * (N₀ + 5)
  let E := exp (k : ℝ)
  let m := ⌊E / 4⌋₊
  have hE : (k : ℝ) + 1 ≤ E := add_one_le_exp _
  have hz : 0 ≤ E / 4 := by dsimp [E]; positivity
  have hm₁ : (m : ℝ) ≤ E / 4 := Nat.floor_le hz
  have hm₂ : E / 4 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm : N₀ + 5 ≤ m := Nat.le_floor (by dsimp [k] at hE; push_cast at *; linarith)
  have hbig : (4 : ℝ) < m := by exact_mod_cast (show 4 < m by omega)
  -- Throughout this block log(n + 1) lies between k and k + 3 / 4.
  have avoid {n : ℕ} (hn₁ : 5 * m ≤ n) (hn₂ : n < 6 * m) : ¬ P n := by
    have hlow : E ≤ (n + 1 : ℕ) := by
      have H : (5 : ℝ) * m ≤ n := by exact_mod_cast hn₁
      push_cast; linarith
    have hhigh : ((n + 1 : ℕ) : ℝ) < exp ((k : ℝ) + 3 / 4) := by
      have H : ((n + 1 : ℕ) : ℝ) ≤ 6 * (m : ℝ) := by exact_mod_cast hn₂
      rw [exp_add]; change _ < E * _
      have := add_one_le_exp (3 / 4 : ℝ)
      nlinarith [mul_nonneg (show 0 ≤ E by positivity) (sub_nonneg.mpr this)]
    have hl : (k : ℝ) ≤ log (n + 1 : ℕ) := (le_log_iff_exp_le (by positivity)).mpr hlow
    have hu := (log_lt_iff_lt_exp (by positivity)).mpr hhigh
    push_cast at hl hu
    have hf : ⌊log (n + 1 : ℕ)⌋ = (k : ℤ) := Int.floor_eq_iff.mpr (by
      push_cast; constructor <;> linarith)
    intro H
    have hfrac := H.1
    rw [Int.fract, hf] at hfrac; push_cast at hfrac; linarith
  have eq : S (6 * m) = S (5 * m) := by
    ext n; simp only [S, mem_filter, mem_range]
    by_cases h : n < 5 * m <;> grind
  have h₅ := hN (5 * m) (by omega)
  have h₆ := hN (6 * m) (by omega)
  change dist ((S (5 * m)).card / ((5 * m : ℕ) : ℝ)) _ < _ at h₅
  change dist ((S (6 * m)).card / ((6 * m : ℕ) : ℝ)) _ < _ at h₆
  rw [eq] at h₆
  rw [Real.dist_eq, abs_lt] at h₅ h₆
  have hA := h₅.2; have hB := h₆.1
  push_cast at hA hB
  have mpos : (0 : ℝ) < m := by linarith
  have A := (div_lt_iff₀ (by positivity : (0 : ℝ) < 5 * m)).mp
    (show ((S (5 * m)).card : ℝ) / (5 * m) < 1 - 3 / 4 + 1 / 100 by linarith only [hA])
  have B := (lt_div_iff₀ (by positivity : (0 : ℝ) < 6 * m)).mp
    (show 1 - 3 / 4 - 1 / 100 < ((S (5 * m)).card : ℝ) / (6 * m) by linarith only [hB])
  linarith

end Real
