/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.PairedPrecinctAudit
import Mathlib.Tactic

open MathlibExt.GameTheory.PairedPrecinctAudit

example : margin (fun _ : Fin 2 => 1) (fun i => (i.val : ℝ))=1 := by
  norm_num [margin, Fin.sum_univ_two, Finset.sum_range_succ]
