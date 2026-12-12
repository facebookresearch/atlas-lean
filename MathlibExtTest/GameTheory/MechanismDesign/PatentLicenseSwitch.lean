/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PatentLicenseSwitch
import Mathlib.Tactic

open MathlibExt.GameTheory.PatentLicenseSwitch

example : earnings 3 1 2 0 - earnings 3 1 0 2=2 * (earnings 3 1 2 2 - earnings 3 1 0 2) := by
  norm_num [earnings]
