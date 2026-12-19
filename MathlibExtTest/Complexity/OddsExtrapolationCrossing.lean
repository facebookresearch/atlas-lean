/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OddsExtrapolationCrossing
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Two and three genuinely different strata have identical mean odds,
-- reciprocal odds and baseline zero shares, while moving the dose in
-- opposite directions reverses which population reports more zeroes.
example :
    let E := fun (f : ℚ → ℚ) => f 1/52+9*f 3/13+15*f 5/52
    let F := fun (f : ℚ → ℚ) => 3*f 2/13+10*f 4/13
    let Z := fun (s x : ℚ) => 1/(1+s*x)
    E id=F id ∧ E (fun x => 1/x)=F (fun x => 1/x) ∧ E (Z 1)=F (Z 1) ∧
      F (Z (1/2))<E (Z (1/2)) ∧ E (Z 2)<F (Z 2) := by norm_num
