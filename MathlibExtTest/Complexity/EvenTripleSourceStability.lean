/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.EvenTripleSourceStability
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Start from actual probabilities on the four latent even-parity states,
-- rather than assuming that the input means are already observed. Across
-- noisily reporting three signs the first singleton and complementary pair
-- have the attenuations used by the stability bound, for arbitrary gains.
example (a b c u : ℝ) :
    let s := fun z : Bool => if z then (1:ℝ) else -1
    let flip := fun r h y : ℝ => (1+r*h*y)/2
    let raw := fun i j k => ∑ l : Bool,∑ m : Bool,
      (1+s l*u)/4*flip a (s l) (s i)*flip b (s m) (s j)*flip c (s l*s m) (s k)
    (∑ i : Bool,∑ j : Bool,∑ k : Bool,s i*raw i j k)=a*u ∧
      (∑ i : Bool,∑ j : Bool,∑ k : Bool,s j*s k*raw i j k)=b*c*u := by
  intro s flip raw; constructor <;> norm_num [s,flip,raw,Fintype.sum_bool] <;> ring
