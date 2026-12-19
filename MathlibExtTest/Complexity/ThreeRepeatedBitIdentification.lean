/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeRepeatedBitIdentification
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let bit := fun (r : ℝ) (x : Bool) => if x then r else 1-r
    let law := fun (q s t : ℝ) (x y z : Bool) =>
      (1-q)*bit s x*bit s y*bit s z+q*bit t x*bit t y*bit t z
    ∀ q s t : ℝ,q∈Set.Ioo (0:ℝ) 1 → s<t → law q s t=law p 0 1 → s=0 ∧ t=1 := by
  rintro bit law q s t hq st same
  have h := three_repeated_bit_identification p 0 1 hp le_rfl zero_lt_one le_rfl
  exact ((h.2.2.2.2.2.2 q s t hq st).mp same).2
