/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.PairwiseEditRadius
import Mathlib.Tactic

open Finset MathlibExt.GameTheory.PairwiseEditRadius

example : margin (fun _ : Fin 5 => 1) ({0, 1, 2} : Finset (Fin 5)) = 1 := by norm_num [margin]
example : margin (fun _ : Fin 5 => 1) ({0, 1} : Finset (Fin 5)) = -1 := by norm_num [margin]
