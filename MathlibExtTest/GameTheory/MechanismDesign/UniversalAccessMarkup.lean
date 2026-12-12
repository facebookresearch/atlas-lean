/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.UniversalAccessMarkup
import Mathlib.Tactic

open MathlibExt.GameTheory.UniversalAccessMarkup

example : utility 6 2 2 4 2 = 0 := by norm_num [utility]
