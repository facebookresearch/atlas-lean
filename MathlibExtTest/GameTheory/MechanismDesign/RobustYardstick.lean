/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RobustYardstick
import Mathlib.Tactic

open MathlibExt.GameTheory.RobustYardstick

example : risk (1 / 2) (3 / 4) (1 / 4)<1 := by norm_num [risk]
