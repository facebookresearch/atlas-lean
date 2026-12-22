/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.SingularHopfSeparatrix
import Mathlib.Tactic.NormNum

/-! # Ecological fold and normal-form tests -/

@[expose] public section

open SingularHopfSeparatrix

-- Equal efficiencies β = 1/3 put the fold at x = 1/3 and y + z = 4/9.
example : deriv (fun x => x * preyGrowth (1/3) (1/3) x (1/9) (1/3)) (1/3) = 0 := by
  apply (preyFold_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num [preyGrowth])).2
  norm_num

-- The w drift is not frozen in the three-dimensional first-order polynomial.
example : normalFormJet (1/8) 1 2 (-3) (-1) (-2) (2, -1, -1) = (1/4, -2, -3/8) := by
  norm_num [normalFormJet, frozenDrift]
