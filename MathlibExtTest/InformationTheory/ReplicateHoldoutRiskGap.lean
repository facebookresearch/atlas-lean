/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ReplicateHoldoutRiskGap
import Mathlib.Tactic

open Set Finset InformationTheory

-- Seeing zero or two same-subject training readings with equal probability is
-- strictly worse than always seeing one, at any positive signal and noise variance.
example (t s : ℝ) (ht : 0<t) (hs : 0<s) : let R := fun k : ℝ => s+t*s/(s+k*t)
    R 1<(R 0+R 2)/2 := by
  intro R; let k := fun b : Bool => if b then 2 else 0
  have cert := (replicate_holdout_risk_gap t s ht hs).2 (fun _ : Bool => 1/2) k
    (by intro; norm_num) (by norm_num)
  by_contra fail; have e : (∑ b : Bool,(1/2:ℝ)*R (k b))≤R (∑ b : Bool,(1/2:ℝ)*(k b:ℝ)) := by
    norm_num [k]; push Not at fail; linarith only [fail]
  have eq := cert.2.2.mp e false (by norm_num); norm_num [k] at eq
