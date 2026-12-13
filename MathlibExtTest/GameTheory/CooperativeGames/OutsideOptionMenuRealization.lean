/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.OutsideOptionMenuRealization
import Mathlib.Tactic

open MathlibExt.GameTheory.OutsideOptionMenuRealization

example : product 5 3 2=3 := by norm_num [product]
