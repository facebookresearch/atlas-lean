/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UrnReplacementLikelihoodBand
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (c : ℝ) :
    let f := fun k : ℕ => ((4:ℝ)^2/(Nat.descFactorial 4 2:ℝ))*
      ((Nat.descFactorial 2 k:ℝ)/2^k)*((Nat.descFactorial 2 (2-k):ℝ)/2^(2-k))
    c ≤ f 0 → c ≤ f 2 → c ≤ f 1 := by
  intro f lo hi
  exact (urn_replacement_likelihood_band 2 2 2 (by decide) (by decide) (by decide)).2 c
    0 1 2 (by decide) (by decide) (by decide) lo hi
