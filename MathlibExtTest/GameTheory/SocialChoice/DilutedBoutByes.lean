/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.DilutedBoutByes
import Mathlib.Tactic

open MathlibExt.GameTheory.DilutedBoutByes

example : champion (3 / 4) 1=5 / 8 := by norm_num [champion]
