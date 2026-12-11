/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PatternFormation.IntegrodifferenceKlausmeier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Ring

@[expose] public section

open Klausmeier MeasureTheory

-- Opposite deterministic jumps distinguish the transport sign as well as the two growth maps.
example (x : ℝ) : seasonStep 3 2 1 1 1 (Measure.dirac 1) (Measure.dirac (-1))
    (fun y => y) (fun _ => 1) x = ((x - 1) ^ 2 - (x - 1), 3 - (x + 1) ^ 2) := by
  simp [seasonStep, reaction, Prod.ext_iff]
  ring

-- With uphill coordinate x, the PDE residual subtracts the downhill speed times the gradient.
example (ν d : ℝ) : pdeResidual 0 0 ν d (fun _ _ => 0) (fun _ x => x) 0 0 = (0, -ν) := by
  simp [pdeResidual, reaction, iteratedDeriv_succ, Prod.ext_iff]

-- For water initially equal to x², a jump of −√T transports a value T to the origin.
-- The water residual there is T − 1, not zero: consistency is a limit, not exact at finite T.
example {T : ℝ} (hT : 0 < T) :
    seasonResidual 0 0 T (Measure.dirac 0) (Measure.dirac (-1))
      (fun _ _ => 0) (fun _ x => x ^ 2) 0 0 = (0, T - 1) := by
  simp [seasonResidual, seasonStep, reaction, Real.sq_sqrt hT.le, Prod.ext_iff]
  field_simp
  ring

-- At the rainfall threshold the two non-desert roots coalesce.
example (u w : ℝ) : reaction 4 2 u w = 0 ↔ (u = 0 ∧ w = 4) ∨ (u = 1 ∧ w = 2) := by
  rw [reaction_eq_zero_iff (by norm_num) (by norm_num)]
  norm_num

-- Below threshold only the desert survives, although real square root is total.
example (u w : ℝ) : reaction 3 2 u w = 0 ↔ u = 0 ∧ w = 3 := by
  rw [reaction_eq_zero_iff (by norm_num) (by norm_num)]
  norm_num

-- The high-density root pairs with the low-water root, not the other way around.
example (u w : ℝ) : reaction 5 2 u w = 0 ↔
    (u = 0 ∧ w = 5) ∨ (u = 2 ∧ w = 1) ∨ (u = 1 / 2 ∧ w = 4) := by
  rw [reaction_eq_zero_iff (by norm_num) (by norm_num)]
  norm_num
