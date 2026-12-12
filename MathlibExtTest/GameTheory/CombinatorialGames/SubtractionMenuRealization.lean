/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CombinatorialGames.SubtractionMenuRealization
import Mathlib.Tactic

open MathlibExt.GameTheory.SubtractionMenuRealization

example : Realizes 3 {0, 2} {1} := by
  intro h cap; interval_cases h <;> decide
