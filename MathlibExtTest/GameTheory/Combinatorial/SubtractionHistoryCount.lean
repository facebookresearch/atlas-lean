/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Combinatorial.SubtractionHistoryCount
import Mathlib.Tactic

open MathlibExt.GameTheory.SubtractionHistoryCount

example : History 3 9 [1, 1, 3, 3, 1] := by norm_num [History]
