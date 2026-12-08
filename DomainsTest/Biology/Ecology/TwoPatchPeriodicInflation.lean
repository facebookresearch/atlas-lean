/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.TwoPatchPeriodicInflation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Filter Topology Set
open Domains.Biology.Ecology.TwoPatchPeriodicInflation

namespace DomainsTest.Biology.Ecology.TwoPatchPeriodicInflation

-- The signal of half-period `1` is `1` on `[0, 1)` and `-1` on `[1, 2)`.
example : switchingSignal 1 (1 / 2) = 1 := by
  have h : Int.fract ((1 / 2 : ℝ) / (2 * 1)) = 1 / 4 := by
    rw [Int.fract_eq_iff]
    exact ⟨by norm_num, by norm_num, 0, by norm_num⟩
  simp only [switchingSignal, h]
  norm_num

example : switchingSignal 1 (3 / 2) = -1 := by
  have h : Int.fract ((3 / 2 : ℝ) / (2 * 1)) = 3 / 4 := by
    rw [Int.fract_eq_iff]
    exact ⟨by norm_num, by norm_num, 0, by norm_num⟩
  simp only [switchingSignal, h]
  norm_num

-- The zero path solves the two-patch model for any growth rates.
example (r₁ r₂ : ℝ → ℝ) (m : ℝ) : IsTwoPatchSolution r₁ r₂ m fun _ => (0, 0) := by
  refine ⟨continuousOn_const, fun t _ => ?_⟩
  convert hasDerivWithinAt_const t (Ici t) ((0 : ℝ), (0 : ℝ)) using 1
  simp

-- The phase flow starts at its initial value.
example (ε m u : ℝ) (x : ℝ × ℝ) : phaseFlow ε m u 0 x = x := by
  simp [phaseFlow]

-- The phase with `u = -1` solves the model with growth rates `-1 - ε` and `1 - ε`.
example (ε m : ℝ) (x : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun s => phaseFlow ε m (-1) s x)
      ((-1 - ε) * (phaseFlow ε m (-1) s x).1 +
          m * ((phaseFlow ε m (-1) s x).2 - (phaseFlow ε m (-1) s x).1),
        (- -1 - ε) * (phaseFlow ε m (-1) s x).2 +
          m * ((phaseFlow ε m (-1) s x).1 - (phaseFlow ε m (-1) s x).2)) s :=
  hasDerivAt_phaseFlow ε m (by norm_num) x s

-- Non-vacuity: every initial value has a solution, here for `m = 1/4` and `T = 1`.
example : ∃ x, IsTwoPatchSolution (fun t => switchingSignal 1 t - 1 / 2)
    (fun t => -switchingSignal 1 t - 1 / 2) (1 / 4) x ∧ x 0 = (1, 2) :=
  ((growthRate_and_inflation_thresholds (ε := 1 / 2) (by norm_num) (by norm_num)).1 (1 / 4) 1
    (by norm_num) (by norm_num)).1 (1, 2)

-- Without dispersal (`m = 0`), both densities of a solution with positive initial densities decay
-- at the mean rate `-ε`, here `-1/2`, for every `T > 0`: each patch is a sink.
example {T : ℝ} (hT : 0 < T) {x : ℝ → ℝ × ℝ}
    (hx : IsTwoPatchSolution (fun t => switchingSignal T t - 1 / 2)
      (fun t => -switchingSignal T t - 1 / 2) 0 x) (h1 : 0 < (x 0).1) (h2 : 0 < (x 0).2) :
    Tendsto (fun t => Real.log (x t).1 / t) atTop (𝓝 (-(1 / 2))) ∧
      Tendsto (fun t => Real.log (x t).2 / t) atTop (𝓝 (-(1 / 2))) := by
  have spec := growthRate_and_inflation_thresholds (ε := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  rw [← spec.2.1 T hT]
  exact (spec.1 0 T le_rfl hT).2 x hx h1 h2

-- Fast switching: the limit `T → 0` holds in the decoupled case `m = 0` too.
example : Tendsto (growthRate (1 / 2) 0) (𝓝[>] 0) (𝓝 (-(1 / 2))) :=
  (growthRate_and_inflation_thresholds (ε := 1 / 2) (by norm_num) (by norm_num)).2.2.2.1 0 le_rfl

-- Slow switching: for `m = 1/4` the growth rate tends to `√(1 + 1/16) - 3/4 > 0`.
example :
    Tendsto (growthRate (1 / 2) (1 / 4)) atTop (𝓝 (√(1 + (1 / 4) ^ 2) - (1 / 4 + 1 / 2))) :=
  (growthRate_and_inflation_thresholds (ε := 1 / 2) (by norm_num) (by norm_num)).2.2.1 (1 / 4)
    (by norm_num)

-- Inflation occurs for `m = 1/4 < (1 - ε²) / (2ε) = 3/4` and long periods.
example : ∃ T, 0 < growthRate (1 / 2) (1 / 4) T := by
  have spec := growthRate_and_inflation_thresholds (ε := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨_, _, _, hthr⟩ := spec.2.2.2.2.2.2.2.1
  obtain ⟨Tstar, -, -, hpos⟩ := hthr (1 / 4) (by norm_num) (by norm_num)
  exact ⟨Tstar + 1, hpos _ (by linarith)⟩

-- Very fast switching never produces inflation, whatever the dispersal rate `m > 0`.
example : ∃ T₀, 0 < T₀ ∧ ∀ m T, 0 < m → 0 < T → T < T₀ → growthRate (1 / 2) m T < 0 := by
  have spec := growthRate_and_inflation_thresholds (ε := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨T₀, hT₀, hfast, -⟩ := spec.2.2.2.2.2.2.2.1
  exact ⟨T₀, hT₀, hfast⟩

-- Inflation needs intermediate dispersal: for `T = 1`, small positive and large `m` give `Δ < 0`.
example : ∃ m₁ m₂, 0 < m₁ ∧ ∀ m, 0 < m → (m < m₁ ∨ m₂ < m) → growthRate (1 / 2) m 1 < 0 :=
  (growthRate_and_inflation_thresholds (ε := 1 / 2) (by norm_num) (by norm_num)).2.2.2.2.2.2.1 1
    (by norm_num)

-- The inflation threshold in the dispersal rate is asymptotic to `exp (-T / 2)` for `ε = 1/2`.
example : Asymptotics.IsEquivalent atTop (dispersalInflationThreshold (1 / 2))
    (fun T => Real.exp (-((1 - 1 / 2) * T))) :=
  (growthRate_and_inflation_thresholds (ε := 1 / 2) (by norm_num) (by norm_num)).2.2.2.2.2.2.2.2

end DomainsTest.Biology.Ecology.TwoPatchPeriodicInflation
