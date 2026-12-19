/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ConversionBaseFeedback
import Mathlib.Tactic

open MathlibExt.GameTheory.ConversionBaseFeedback

example : resets 4 0 3 1 2 3 := by norm_num [resets]
