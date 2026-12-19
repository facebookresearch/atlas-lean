/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairLinkDispersion
import Mathlib.Tactic

open MathlibExt.GameTheory.FairLinkDispersion

example : share 0 (1 / 2) (1 / 2) - share 0 0 1=1 / 12 := by norm_num [share]
