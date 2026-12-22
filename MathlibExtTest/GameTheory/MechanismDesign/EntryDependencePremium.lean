/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.EntryDependencePremium
import Mathlib.Tactic

open MathlibExt.GameTheory.EntryDependencePremium

example : price 12 (price 10 6 12) 11 - price 10 6 12 - price 10 6 11 + 6 = -3 := by
  norm_num [price]
