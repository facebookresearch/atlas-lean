/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.ReplicatedInputRent
import Mathlib.Tactic

open MathlibExt.GameTheory.ReplicatedInputRent

example : ¬holds 4 2 (3 / 4) (1 / 4) ![1, 3] := by
  intro valid; have z := valid 4 le_rfl ({1} : Finset (Fin 2)); norm_num at z
