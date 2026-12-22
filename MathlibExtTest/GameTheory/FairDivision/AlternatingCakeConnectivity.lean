/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.AlternatingCakeConnectivity
import Mathlib.Tactic

open MathlibExt.GameTheory.AlternatingCakeConnectivity

example : shares 4 4 (1 / 2) true=(9 / 2, 4) := by norm_num [shares]
