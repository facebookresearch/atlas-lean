/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CappedRunnerUpSale
import Mathlib.Tactic

open MathlibExt.GameTheory.CappedRunnerUpSale

example : cash (1 / 2) 2 3 1 5 2=(1, 1) := by norm_num [cash]
