/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.ElectorateCutRecovery
import Mathlib.Tactic

open MathlibExt.GameTheory.ElectorateCutRecovery

example : support (fun _ => 1) (fun _ i => if i=0 then 1 / 4 else 1 / 8) 2=3 / 4 := by
  change (∑ _ ∈ Finset.range 2,∑ i : Fin 2, if i=0 then (1 / 4 : ℝ) else 1 / 8)=3 / 4
  norm_num [Fin.sum_univ_two]
