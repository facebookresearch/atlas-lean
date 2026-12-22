/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.IntegratedSupplierPivots
import Mathlib.Tactic

open MathlibExt.GameTheory.IntegratedSupplierPivots

example : share (fun u => u ^ 2)=1 / 3 := by norm_num [share, integral_pow]
