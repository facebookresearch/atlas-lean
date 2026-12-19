/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ContrarianPanelMarginPhase
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Enumerate the two conditional binomial count laws, including the number
-- of words with that vote count. Marginally the reader beats guessing, yet
-- among nine votes an 8-to-1 majority and a 9-to-0 majority point oppositely.
example :
    let T := fun n j (p : ℚ) => (n.choose j:ℚ)*p^j*(1-p)^(n-j)
    let yes := fun n j => (3/4:ℚ)*T n j (4/5)+(1/4)*T n j (1/17)
    yes 1 1>1/2 ∧ yes 9 8>yes 9 1 ∧ yes 9 9<yes 9 0 := by norm_num [Nat.choose]
