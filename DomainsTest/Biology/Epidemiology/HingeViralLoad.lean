/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.HingeViralLoad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Tests of the hinge model of log viral load: its control points, the windows of tests with
limits of detection `10³` (PCR), `10⁵` (rapid antigen) and `10⁶`, their endpoints, a limit above
the culture threshold and one below `10³`, and the total log-proportional infectiousness. -/

open Set
open Domains.Biology.Epidemiology.HingeViralLoad

namespace DomainsTest.Biology.Epidemiology.HingeViralLoad

/-! The control points `(3, 3)`, `(5, 9)` and `(10, 6)`: the log viral load rises by `3` a day to
its peak `9` on day `5`, then falls by `3 / 5` a day, and reaches `3` again on day `15`. -/

example : logViralLoad 3 5 9 10 3 = 3 := by norm_num [logViralLoad]

example : logViralLoad 3 5 9 10 5 = 9 := by norm_num [logViralLoad]

example : logViralLoad 3 5 9 10 10 = 6 := by norm_num [logViralLoad]

example : logViralLoad 3 5 9 10 4 = 6 := by norm_num [logViralLoad]

example : logViralLoad 3 5 9 10 15 = 3 := by norm_num [logViralLoad]

-- Outside `[t₀, 15]` the continued pieces lie below `3`.
example : logViralLoad 3 5 9 10 2 = 0 := by norm_num [logViralLoad]

example : logViralLoad 3 5 9 10 20 = 0 := by norm_num [logViralLoad]

/-! The detectable windows. -/

-- PCR, `ℓ = 3`: from `t₀` to recovery.
example : {t | 3 ≤ t ∧ (3 : ℝ) ≤ logViralLoad 3 5 9 10 t} = Icc 3 15 := by
  rw [(detectable_window (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)).1]
  norm_num

-- Rapid antigen test, `ℓ = 5`.
example : {t | 3 ≤ t ∧ (5 : ℝ) ≤ logViralLoad 3 5 9 10 t} = Icc (11 / 3) (35 / 3) := by
  rw [(detectable_window (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1]
  norm_num

example : {t | 3 ≤ t ∧ (5 : ℝ) < logViralLoad 3 5 9 10 t} = Ioo (11 / 3) (35 / 3) := by
  rw [(detectable_window (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2]
  norm_num

-- At the culture threshold, `ℓ = 6`, the window is the closure `[4, 10]` of the infectious window,
-- which it contains: the boundary case of `ℓ ≤ 6`.
example : {t | 3 ≤ t ∧ (6 : ℝ) ≤ logViralLoad 3 5 9 10 t} = Icc 4 10 := by
  rw [(detectable_window (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1]
  norm_num

example : {t | 6 < logViralLoad 3 5 9 10 t} ⊆ {t | 3 ≤ t ∧ (6 : ℝ) < logViralLoad 3 5 9 10 t} :=
  (infectious_window (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.1.2
    le_rfl

-- At the endpoint `a₅ = 11 / 3` the viral load equals the limit: the closed window contains it,
-- the set of times above the limit does not.
example : logViralLoad 3 5 9 10 (11 / 3) = 5 := by norm_num [logViralLoad]

example : (11 / 3 : ℝ) ∈ {t | 3 ≤ t ∧ (5 : ℝ) ≤ logViralLoad 3 5 9 10 t} := by
  norm_num [logViralLoad]

example : (11 / 3 : ℝ) ∉ {t | 3 ≤ t ∧ (5 : ℝ) < logViralLoad 3 5 9 10 t} := by
  norm_num [logViralLoad]

-- Below `10³` the window starts at `t₀`, not at the formula's `a₁ = 7 / 3`, where only the
-- continued rising piece reaches `1`: this is why the window needs `3 ≤ ℓ`.
example : logViralLoad 3 5 9 10 (7 / 3) = 1 := by norm_num [logViralLoad]

example : (7 / 3 : ℝ) ∉ {t | 3 ≤ t ∧ (1 : ℝ) ≤ logViralLoad 3 5 9 10 t} := by
  norm_num

example :
    (7 / 3 : ℝ) ∈ Icc (3 + (1 - 3) * (5 - 3) / (9 - 3)) (5 + (9 - 1) * (10 - 5) / (9 - 6)) := by
  norm_num

/-! The infectious window `(4, 10)`. -/

example : {t | 6 < logViralLoad 3 5 9 10 t} = Ioo 4 10 := by
  rw [(infectious_window (ℓ := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1]
  norm_num

-- The rapid antigen test detects the infection at every infectious time, `1 / 3` of a day before
-- infectiousness begins; PCR does so a day before.
example : {t | 6 < logViralLoad 3 5 9 10 t} ⊆ {t | 3 ≤ t ∧ (5 : ℝ) ≤ logViralLoad 3 5 9 10 t} :=
  (infectious_window (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1.2
    (by norm_num)

example : (3 + 3 * (5 - 3) / (9 - 3) : ℝ) - (3 + (5 - 3) * (5 - 3) / (9 - 3)) = 1 / 3 := by
  norm_num

example : (3 + 3 * (5 - 3) / (9 - 3) : ℝ) - (3 + (3 - 3) * (5 - 3) / (9 - 3)) = 1 := by
  norm_num

-- A test with limit of detection `10⁷`, above the culture threshold, misses the infectious
-- time `21 / 5`, where the log viral load is `33 / 5`.
example : ¬ {t | 6 < logViralLoad 3 5 9 10 t} ⊆
    {t | 3 ≤ t ∧ (7 : ℝ) ≤ logViralLoad 3 5 9 10 t} := by
  rw [(infectious_window (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2.1]
  norm_num

example : logViralLoad 3 5 9 10 (21 / 5) = 33 / 5 := by norm_num [logViralLoad]

/-! The total log-proportional infectiousness: a triangle of height `3` over `(4, 10)`. -/

example : ∫ t, max (logViralLoad 3 5 9 10 t - 6) 0 = 9 := by
  rw [(integral_infectiousness (by norm_num) (by norm_num) (by norm_num)).2]
  norm_num

end DomainsTest.Biology.Epidemiology.HingeViralLoad
