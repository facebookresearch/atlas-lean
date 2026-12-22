/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.CumulativeBallotErasure
import Mathlib.Tactic

open MathlibExt.GameTheory.CumulativeBallotErasure

example : floorScore (I := Fin 2) 1 (fun i => if i=0 then 1 else 0) {0}=0 := by decide
