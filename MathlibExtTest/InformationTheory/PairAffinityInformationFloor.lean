/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PairAffinityInformationFloor

open InformationTheory Finset Real

-- The power-one endpoint has unit mean overlap even when the two positive rows differ.
example := by
  let w := fun _ : Bool => (1/2:ℝ)
  let q := fun a y : Bool => if a=y then (3/4:ℝ) else 1/4
  have h := pair_affinity_information_floor w q (by intro a; norm_num [w]) (by norm_num [w])
    (by intro a y; dsimp [q]; positivity) (by intro a; cases a <;> norm_num [q])
  exact h.2.2 false
