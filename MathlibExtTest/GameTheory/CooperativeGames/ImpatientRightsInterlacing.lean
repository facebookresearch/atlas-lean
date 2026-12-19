/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.ImpatientRightsInterlacing
import Mathlib.Tactic

open MathlibExt.GameTheory.ImpatientRightsInterlacing

example : value 0 (fun _ => 1) (fun _ => 1)=0 := by simp [value]
