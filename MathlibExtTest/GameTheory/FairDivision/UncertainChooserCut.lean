/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.UncertainChooserCut
import Mathlib.Tactic

open MathlibExt.GameTheory.UncertainChooserCut

example : share (fun k => k / 4) 3 2 = 1 / 4 := by norm_num [share]
