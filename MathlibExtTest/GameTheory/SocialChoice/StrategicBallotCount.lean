/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.StrategicBallotCount
import Mathlib.Tactic

open MathlibExt.GameTheory.StrategicBallotCount

example : ways 3 (fun j => (j : ℝ)) 2 []=1 := rfl
