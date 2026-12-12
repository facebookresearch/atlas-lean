/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoLevelNoiseExtremizer
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (f : Bool → ℝ) := two_level_noise_extremizer (fun _ : Bool => (1/2:ℝ)) f
  (by intros; norm_num) (by norm_num [Fintype.sum_bool]) (p := 3/2) (r := 1/2)
  ⟨by norm_num,by norm_num⟩ ⟨by norm_num,by norm_num⟩
