/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoStratumFrontierInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (p a b c d : ℝ)
    (obs : (p*a+(1-p)*c,p*a^2+(1-p)*c^2) = ((1/2:ℝ),1/2) ∧
      (p*a+(1-p)*d,p*a^2+(1-p)*d^2) = ((3/2:ℝ),9/2) ∧
      (p*b+(1-p)*d,p*b^2+(1-p)*d^2) = ((5/2:ℝ),13/2)) :
    p=1/2 ∧ a=0 ∧ b=2 ∧ c=1 ∧ d=3 := by
  have h := (two_stratum_frontier_inverse (1/2) 0 2 1 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 p a b c d
  apply h.mp; obtain ⟨l,k,r⟩ := obs; dsimp only
  apply Prod.ext; · convert l using 1; norm_num
  apply Prod.ext
  · convert k using 1; norm_num
  · convert r using 1; norm_num
