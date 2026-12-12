/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ChannelTestMetaConverse

open InformationTheory

-- A stochastic decoder with repeated encoder rows still admits a common test.
example := channel_test_meta_converse (M := 2) (X := Unit) (Y := Bool) (by decide)
  (fun _ _ => 1) (fun _ _ => (1:ℝ)/2) (by norm_num) (by simp) (by norm_num) (by norm_num)
