/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.TransferablePetitionCosigners
import Mathlib.Tactic

open MathlibExt.GameTheory.TransferablePetitionCosigners

example : gain 1 1 (fun _ : Fin 2 => 1)=1 / 9 := by norm_num [gain, Fin.sum_univ_two]
