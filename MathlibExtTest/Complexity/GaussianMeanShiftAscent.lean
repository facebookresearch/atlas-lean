/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianMeanShiftAscent
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example {I : Type*} [Fintype I] [Nonempty I] (c w : I → ℝ) (pos : ∀ i, 0 < w i)
    (v : ℝ) (hv : 0 < v) (x : ℝ) :
    let k := fun u i => w i*exp (-((u-c i)^2)/(2*v))
    let L := fun u => ∑ i,k u i
    let y := ∑ i,(k x i/L x)*c i
    L y ≤ L x → y = x := by
  intro k L y le; by_contra ne
  have h := (gaussian_mean_shift_ascent c w pos v hv).2.2 x |>.mpr ne
  have p u : 0 < L u := sum_pos (fun i _ => mul_pos (pos i) (exp_pos _)) univ_nonempty
  exact (Real.log_le_log (p y) le).not_gt h
