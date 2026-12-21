/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LeastNoiseUnbiasedReadout
import Mathlib.Tactic

open Finset InformationTheory

-- Opposite 3:1 odds with a balanced prior force the optimal unbiased decoder
-- outside [0,1]. Its squared risk is 3/4, despite the binary target.
example : let p := fun b : Bool => if b then (1/4:ℝ) else 3/4
    let q := fun b : Bool => if b then (3/4:ℝ) else 1/4
    let g := fun b : Bool => if b then (3/2:ℝ) else -1/2
    (∑ i, ((1/2)*p i*(g i)^2 + (1/2)*q i*(g i-1)^2)) = 3/4 := by
  intro p q g
  have distinct : p ≠ q := by intro eq; have e := congrFun eq true; norm_num [p,q] at e
  have h := least_noise_unbiased_readout p q (1/2)
    (by norm_num [p]) (by norm_num [q]) distinct (by intro i; cases i <;> norm_num [p,q])
  convert h.2.2.1 using 1 <;> norm_num [p,q,g]
