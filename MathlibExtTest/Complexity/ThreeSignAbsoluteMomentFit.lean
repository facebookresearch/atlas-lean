/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeSignAbsoluteMomentFit
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- These two distinct boundary triples have equal second and fourth moments, but
-- measuring the mean absolute sum distinguishes them. Average over actual signs.
example :
    let E := fun (f : ℚ → ℚ) => (f 1+f (-1))/2
    let read := fun (a b c : ℚ) (f : ℚ → ℚ) => E fun x => E fun y => E fun z => f (a*x+b*y+c*z)
    read 11 6 5 (·^2)=read 10 9 1 (·^2) ∧ read 11 6 5 (·^4)=read 10 9 1 (·^4) ∧
      read 11 6 5 abs=11 ∧ read 10 9 1 abs=10 := by
  intro E read; norm_num [E,read]
