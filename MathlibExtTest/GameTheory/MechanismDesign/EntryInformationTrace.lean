/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.EntryInformationTrace
import Mathlib.Tactic

open MathlibExt.GameTheory.EntryInformationTrace

example : premium (fun _ : Fin 2 => 1 / 2) (fun i => if i=0 then -1 else 1) 0 0=1 / 2 := by
  norm_num [premium, Fin.sum_univ_two]
