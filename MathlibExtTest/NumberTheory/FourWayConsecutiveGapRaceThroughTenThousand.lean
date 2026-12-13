/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FourWayConsecutiveGapRaceThroughTenThousand

import Mathlib

example :
    let ps := (List.range 10000).filter fun p ↦ decide p.Prime
    ((ps.zip ps.tail).filter fun v ↦ v.2 - v.1 == 36) = [(9551, 9587)] :=
  MetaMathlibExt.four_way_consecutive_gap_race_through_ten_thousand.2.2.2
