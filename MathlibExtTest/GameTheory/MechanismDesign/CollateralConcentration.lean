/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CollateralConcentration
import Mathlib.Tactic

open MathlibExt.GameTheory.CollateralConcentration

example : response (21 / 8) (7 / 2) (1 / 2) := by norm_num [response]
