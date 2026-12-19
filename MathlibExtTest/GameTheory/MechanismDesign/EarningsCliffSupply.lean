/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.EarningsCliffSupply
import Mathlib.Tactic

open MathlibExt.GameTheory.EarningsCliffSupply

example : net 1 (3 / 2) (2 / 3) > net 1 (3 / 2) (3 / 2) := by norm_num [net]
