/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.LargestClaimPooling
import Mathlib.Tactic

open MathlibExt.GameTheory.LargestClaimPooling

example : total (fun i : Bool => if i then 2 else 5) 3=5 := by norm_num [total]
