/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MatchingMarkets.HousingPaymentCorridor
import Mathlib.Tactic

open MathlibExt.GameTheory.HousingPaymentCorridor

example : delivers 1 (fun _ => 3) (fun _ => 0) 3 (fun _ => 0) := by simp [delivers]
