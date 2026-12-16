/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.BitErrorInformationConverse

open InformationTheory

-- One transmitted bit with an independent one-point observation and a constant decoder.
example := bit_error_information_converse (Y := Unit) (by decide : 0 < 1) (fun _ => 1)
  (fun _ _ => (1:ℝ)/2) (fun _ _ => false) (by simp) (by simp) (by norm_num)
  (by intro; simp [Finset.sum_const, nsmul_eq_mul]) (by norm_num)
