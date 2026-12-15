/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.UnitDemandCapExposure
import Mathlib.Tactic

open MathlibExt.GameTheory.UnitDemandCapExposure

example : net (fun _ : Fin 3 => 1 / 3) (fun _ => 1 / 3)=0 := by norm_num [net]
