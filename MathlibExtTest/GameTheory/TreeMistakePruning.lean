/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.TreeMistakePruning
import Mathlib.Tactic

open MathlibExt.GameTheory.TreeMistakePruning

example : value (.branch .leaf (.branch .leaf .leaf)) = 3 / 4 := by norm_num [value]
