/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HardSemifinalSevenGameThreshold
import Mathlib.Tactic

-- Count win/loss tickets by extending the actual final one game at a time.
private def tally (a b : ℕ) : ℕ → ℕ → ℕ
  | 0,j => if j=0 then 1 else 0
  | n+1,j => b*tally a b n j+(if j=0 then 0 else a*tally a b n (j-1))
private def series (a b n : ℕ) := (((List.range (n+1)).filter (fun j => n<2*j)).map
  (tally a b n)).sum
-- Strengths 20,22,15,15. Multiply both brackets by their common positive denominator.
private def preferHard (n : ℕ) := let u := series 20 15 n; let v := series 20 22 n
  decide (u*35*37*42^n>42*(22*v*35^n+15*u*42^n))

example : preferHard 3=false ∧ preferHard 5=false ∧ preferHard 7=true := by decide
