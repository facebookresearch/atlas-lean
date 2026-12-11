/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PatternFormation.FluxAuxinPinDivergence
import Mathlib.Tactic.NormNum

open Domains.Biology.AuxinRing Filter Real Set
open scoped Topology

-- Interchanging the cells reverses both the passive and the active terms.
example : membraneFlux 2 3 5 1 4 2 = 62 ∧ membraneFlux 2 3 1 5 2 4 = -62 := by
  norm_num [membraneFlux]

-- A forward carrier at cell 2 of a three-cell ring carries auxin to cell 0, not to cell 1.
example : let x : Fin 3 → ℝ × ℝ × ℝ := fun i => (1, if i = 2 then 2 else 0, 0)
    ringField (n := 0) 1 1 1 1 x 0 = (2, 0, 0) ∧
    ringField (n := 0) 1 1 1 1 x 2 = (-2, 2, 0) := by
  have hwrap : (-1 : Fin 3) = 2 := by decide
  norm_num [ringField, membraneFlux, Fin.reduceSub, Fin.reduceAdd, hwrap]

-- At the threshold (gain 1) the excess is constant, not singular.
example (t : ℝ) : ringProfile 1 1 2 1 1 t = (1, exp (-t) + 1, exp (-t)) := by
  norm_num [ringProfile]

-- With all rates and auxin equal to 1, initial PIN (3,1) gives a pole at log 2 at every cell.
example : let x : ℝ → Fin 5 → ℝ × ℝ × ℝ := fun t _ => ringProfile 1 1 3 1 2 t
    x 0 = (fun _ => (1, 3, 1)) ∧
    IsIntegralCurveOn x (fun _ => ringField (n := 2) 1 1 1 1) (Ico 0 (log 2)) ∧
    ∀ i, Tendsto (fun t => (x t i).2.1) (𝓝[<] log 2) atTop := by
  have h := quadratic_ring_blowup 2 (α := 1) (β := 1) (lambda := 1) (αp := 1) (βp := 1)
    (μ := 1) (u := 3) (v := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h.2
