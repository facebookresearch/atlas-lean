/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.LinearERKIdentifiability
import Mathlib.Tactic.NormNum

/-! # Checks for the linear ERK prediction map -/

open LinearERK

-- Repeated rates use the linear-times-exponential solution, not a quotient by zero.
example (t : ℝ) : (concentrations (1, 1, 0) t).2.1 = 5 * t * Real.exp (-t) := by
  simp [concentrations]

-- Off the diagonal the difference of exponentials has the opposite sign to the rate gap here.
example (t : ℝ) : (concentrations (2, 1, 0) t).2.1 =
    10 * (Real.exp (-t) - Real.exp (-2 * t)) := by
  norm_num [concentrations]

-- The strict upper bound on processivity is necessary: at one the second rate disappears.
example (t : ℝ) : concentrations (1, 1, 1) t = concentrations (1, 2, 1) t := by
  norm_num [concentrations]

-- Three distinct nonzero sample times distinguish a repeated-rate triple from a different triple.
example (t : Fin 3 → ℝ) (ht : Function.Injective t) (hn : ∀ i, t i ≠ 0) :
    (fun i => concentrations (1, 1, 0) (t i)) ≠ (fun i => concentrations (1, 2, 0) (t i)) := by
  intro h
  have he : ((1, 1, 0) : ℝ × ℝ × ℝ) = (1, 2, 0) := predictionMap_injOn t ht hn
    (by norm_num [Set.mem_ofPred_eq, Set.mem_Ico]) (by norm_num [Set.mem_ofPred_eq, Set.mem_Ico]) h
  have hl := congrArg (fun s : ℝ × ℝ × ℝ => s.2.1) he
  norm_num at hl
