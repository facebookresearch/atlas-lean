/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.AlternatingEstateInstallments
import Mathlib.Tactic

open MathlibExt.GameTheory.AlternatingEstateInstallments

example : schedule 0 (1 / 2) (fun _ => 1 / 4) (fun _ => 0) := by
  norm_num [schedule, Fin.sum_univ_one]
