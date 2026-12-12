/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.DistrictFinalistRevenue
import Mathlib.Tactic

open MathlibExt.GameTheory.DistrictFinalistRevenue

example : collisions (fun j : Bool => if j then 2 else 4) 2=7 := by
  norm_num [collisions, Nat.choose]
