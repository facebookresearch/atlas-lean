/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RarePrevalenceDoubleDiscord
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Enumerate both discordance events, conditioning only once on the hidden propensity.
example :
    let E := fun (p : ℚ) (f : Bool → ℚ) => p*f true+(1-p)*f false
    let four := fun p => E p fun a => E p fun b => E p fun c => E p fun d =>
      if a≠b ∧ c≠d then 1 else 0
    let pair := fun p => E p fun a => E p fun b => if a≠b then 1 else 0
    (1/4:ℚ)*pair 0+(3/4)*pair (1/3)=1/3 ∧
      (1/4:ℚ)*four 0+(3/4)*four (1/3)=4/27 ∧ (4/27:ℚ)<1/6 := by
  intro E four pair; norm_num [E,four,pair]
