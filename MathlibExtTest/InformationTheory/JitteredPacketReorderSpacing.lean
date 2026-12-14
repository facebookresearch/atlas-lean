/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.JitteredPacketReorderSpacing
import Mathlib.Tactic

open MeasureTheory InformationTheory

-- Sending the first two together and waiting half a unit for the third
-- costs 1/16 relative to sending at quarter-unit intervals.
example : let J := fun x y : ℝ => ∫ u in y..max y (1-x),(1-x-u)*(u-y)
    let P := fun x y : ℝ => (∫ u in (0:ℝ)..1-x,1-x-u)+(∫ u in y..1,u-y)-J x y
    P 0 (1/2)-P (1/4) (1/4)=1/16 := by
  intro J P
  have h := (jittered_packet_reorder_spacing 0 (1/2) (by constructor <;> norm_num)
    (by constructor <;> norm_num)).2.2.2.1
  convert h using 1 <;> norm_num [J,P]
