/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FiveSignNonnegativeBias
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Derive the three minority-count bin probabilities from the binomial histogram.
example (u a b c : ℝ) :
    let p := (1+u)/2
    let H := fun j : ℕ => ((5:ℕ).choose j:ℝ)*p^j*(1-p)^(5-j)
    (H 0+H 5)*a+(H 1+H 4)*b+(H 2+H 3)*c=
      (a*(1+10*u^2+5*(u^2)^2)+b*(5*(1-u^2)*(1+3*u^2))+c*(10*(1-u^2)^2))/16 := by
  intro p H; norm_num [p,H,Nat.choose]; ring
