/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HalfSurvivalTieRedraw
import Mathlib.Tactic

-- Track the two possible equal scores separately, including their first
-- release direction. The same tie counts mask different left-win rates.
example :
    let clocks := fun (p q w : ℚ) n => p*q*(w*p+(1-w)*q)^n+
      (1-p)*(1-q)*(w*(1-p)+(1-w)*(1-q))^n
    let left := fun p q w : ℚ => p*q*(1-w)*(1-q)+(1-p)*(1-q)*w*p
    (∀ n : ℕ,clocks (1/4) (5/8) (1/3) n=clocks (1/8) (7/12) (2/11) n) ∧
      left (1/8) (7/12) (2/11)<left (1/4) (5/8) (1/3) := by
  intro clocks left; refine ⟨?_,by norm_num [left]⟩; intro n; norm_num [clocks]; ring
