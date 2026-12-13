/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.BargainingScaleWindows
import Mathlib.Tactic

open MathlibExt.GameTheory.BargainingScaleWindows

example : guarantee (fun _ : Fin 2 => 3) (fun _ => 4) (1 / 2) 0=3 / 2 := by norm_num [guarantee]
