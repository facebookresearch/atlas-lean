/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ConditionalPredictionInformation

open InformationTheory

-- The coarse observation may have a null value while the fine observation determines the response.
example := conditional_prediction_information (X := Bool) (Z := Bool) (Y := Bool) (E := ℝ)
  (fun _ z => if z then 0 else 1/2) (fun x y => if x = y then 1 else 0)
  (by intros; split <;> norm_num) (by norm_num) (by intros; split <;> norm_num) (by simp)
  (fun y => if y then 1 else -1) (by intro y; cases y <;> norm_num)
