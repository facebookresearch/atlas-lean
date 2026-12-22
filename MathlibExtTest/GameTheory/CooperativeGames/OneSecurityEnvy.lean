/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.OneSecurityEnvy
import Mathlib.Tactic

open MathlibExt.GameTheory.OneSecurityEnvy

example : Protected {0, 1, 3} (fun i => if i=1 then 7 else 2 * i)
    (fun i => if i=1 then -7 else -2 * i) (5 / 4, 1) (5 / 2) := by
  norm_num [Protected, Finset.forall_mem_insert]
