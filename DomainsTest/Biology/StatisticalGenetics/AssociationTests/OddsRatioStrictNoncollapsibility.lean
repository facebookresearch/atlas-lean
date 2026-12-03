/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.AssociationTests.OddsRatioStrictNoncollapsibility
import Mathlib.Tactic.NormNum

open Domains.Biology.StatisticalGenetics.OddsRatioCollapsibility

-- Common stratum odds ratio ψ = 2 > 1 contracts strictly into (1, 2) under equal mixing.
example :
    let r : Bool → Bool → ℝ := fun x z =>
      if x then (if z then 1 / 3 else 8 / 9) else (if z then 1 / 5 else 4 / 5)
    let ω := odds ((1 / 2 : ℝ) * r true true + (1 - 1 / 2) * r true false) /
      odds ((1 / 2 : ℝ) * r false true + (1 - 1 / 2) * r false false)
    1 < ω ∧ ω < 2 :=
  (marginalOddsRatio_strictly_between (1 / 2) (by norm_num) (by norm_num)
    (fun x z => if x then (if z then 1 / 3 else 8 / 9) else (if z then 1 / 5 else 4 / 5))
    (by intro x z; cases x <;> cases z <;> norm_num)
    (by intro x z; cases x <;> cases z <;> norm_num) 2
    (by intro z; cases z <;> norm_num [odds]) (by norm_num)
    (by norm_num)).1 (by norm_num)

-- Common stratum odds ratio ψ = 1 / 2 < 1 contracts strictly into (1 / 2, 1) under equal mixing.
example :
    let r : Bool → Bool → ℝ := fun x z =>
      if x then (if z then 1 / 5 else 4 / 5) else (if z then 1 / 3 else 8 / 9)
    let ω := odds ((1 / 2 : ℝ) * r true true + (1 - 1 / 2) * r true false) /
      odds ((1 / 2 : ℝ) * r false true + (1 - 1 / 2) * r false false)
    (1 / 2 : ℝ) < ω ∧ ω < 1 :=
  (marginalOddsRatio_strictly_between (1 / 2) (by norm_num) (by norm_num)
    (fun x z => if x then (if z then 1 / 5 else 4 / 5) else (if z then 1 / 3 else 8 / 9))
    (by intro x z; cases x <;> cases z <;> norm_num)
    (by intro x z; cases x <;> cases z <;> norm_num) (1 / 2)
    (by intro z; cases z <;> norm_num [odds]) (by norm_num)
    (by norm_num)).2 (by norm_num)
