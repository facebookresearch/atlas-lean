/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.DecoderOnlyBinningBound

open InformationTheory

-- An alphabet with deterministic side information has rows with zero atoms.
example := decoder_only_binning_bound (X := Bool) (Y := Bool) (fun _ => 1/2)
  (fun y x => if y = x then 1 else 0) (by norm_num) (by norm_num) (by intros; split <;> norm_num)
  (by simp) 0 (by norm_num : (0:ℝ) < 1)
