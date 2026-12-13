/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.CircularProxyConcentration
import Mathlib.Tactic

open MathlibExt.GameTheory.CircularProxyConcentration

example : ¬safe (fun i => 4 * (i / 2) + i % 2) 3 6 := by
  intro good; have bad := good 1 3 le_rfl; norm_num at bad
