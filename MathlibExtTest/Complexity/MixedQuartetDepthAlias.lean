/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MixedQuartetDepthAlias
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Randomize the split uniformly; one topology leaves a given pair on the same side.
-- The other two multiply its pendant mean by the product of n fresh internal signs.
example :
    let E := fun (t : ℚ) (f : ℚ → ℚ) => ((1+t)*f 1+(1-t)*f (-1))/2
    let one := fun t => E t id
    let two := fun t => E t fun a => E t fun b => a*b
    let three := fun t => E t fun a => E t fun b => E t fun c => a*b*c
    let mix := fun (g : ℚ) (f : ℚ → ℚ) t => g*(1+f t+f t)/3
    mix (4/5) one (1/4)=mix (3/5) one (1/2) ∧ mix (4/5) two (1/4)=mix (3/5) two (1/2) ∧
      mix (4/5) three (1/4)≠mix (3/5) three (1/2) := by
  intro E one two three mix; norm_num [mix,one,two,three,E]
