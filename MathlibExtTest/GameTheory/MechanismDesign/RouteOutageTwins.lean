/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RouteOutageTwins
import Mathlib.Tactic

open MathlibExt.GameTheory.RouteOutageTwins

example : flow 2 4 1=0 ∧ flow 2 4 5=2 := by norm_num [flow]
