/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.PearsonChannelCenters

open InformationTheory Real

-- Both formulas allow input rows of weight zero as long as the weights sum to one.
example := (pearson_channel_centers (fun x : Bool => if x then (1 : ℝ) else 0)
  (fun x y : Bool => if x = y then 2 / 3 else 1 / 3)
  (by intro x; cases x <;> norm_num) (by norm_num)
  (by intro x y; split <;> norm_num) (by intro x; cases x <;> norm_num)).2.2
