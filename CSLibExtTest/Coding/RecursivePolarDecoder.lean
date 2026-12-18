/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.RecursivePolarDecoder

open Cslib.CodingTheory.RecursivePolar

-- Unequal rational priors and two forced transform bits, with the other two erased.
-- Here the left child source differs from its completion; feeding the latter back by mistake
-- would change the third reported bias from 12/25 to 4/7 and reverse the third decision.
private def prior : Word ℚ 2 := ((1 / 4, 2 / 3), (1 / 3, 3 / 4))
private def observed : Word (Option Bool) 2 := ((none, some true), (none, some false))

example : let r := decode 2 prior observed
    r.val.source = ((true, true), (false, false)) ∧
      r.val.completed = ((false, true), (false, false)) ∧
      r.val.biases = ((35 / 72, 25 / 74), (12 / 25, 9 / 13)) ∧ r.cost = 16 := by
  norm_num [prior, observed, decode, sweep, xorBias, retainedBias,
    InformationTheory.PolarTransform.polarBits, Option.getD]

-- An impossible supplied one is still respected under an all-zero source prior. The right
-- child visits a zero denominator, which yields zero by convention. No error estimate applies.
example : let p : Word ℚ 2 := ((0, 0), (0, 0))
    let w : Word (Option Bool) 2 := ((some true, none), (none, some false))
    let r := decode 2 p w
    r.val.completed = ((true, false), (false, false)) ∧ r.val.source = r.val.completed ∧
      r.val.biases = p ∧ r.cost = 16 := by
  norm_num [prior, observed, decode, sweep, xorBias, retainedBias,
    InformationTheory.PolarTransform.polarBits, Option.getD]

-- At one symbol the tie goes to one if erased, but a supplied zero overrides the tie.
example : (decode 0 (1 / 2 : ℚ) none).val.completed = true ∧
    (decode 0 (1 / 2 : ℚ) (some false)).val.completed = false ∧
    (decode 0 (1 / 2 : ℚ) none).cost = 1 := by
  norm_num [prior, observed, decode, sweep, xorBias, retainedBias,
    InformationTheory.PolarTransform.polarBits, Option.getD]
