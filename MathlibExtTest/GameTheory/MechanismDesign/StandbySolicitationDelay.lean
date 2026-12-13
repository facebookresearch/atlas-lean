/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.StandbySolicitationDelay
import Mathlib.Tactic

open MathlibExt.GameTheory.StandbySolicitationDelay

example : cost true 0 (55 / 128) (5 / 8)=11055 / 16384 := by norm_num [cost]
