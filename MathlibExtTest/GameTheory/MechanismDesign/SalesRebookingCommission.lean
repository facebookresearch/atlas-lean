/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SalesRebookingCommission
import Mathlib.Tactic

open MathlibExt.GameTheory.SalesRebookingCommission

example : bill (fun _ => (1 / 2 : ℝ)) 4=2 := by norm_num [bill]
