/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MovingMaximumDirectionReadout
import Mathlib.Tactic

open Set InformationTheory

-- At two-to-one cuts a second model with greater-tap mass 3/4 cannot
-- reproduce the directional readings of the reversed model with mass 1/4.
example : let E := fun (a p q : ℝ) => a*p+max ((1-a)*p) (a*q)+(1-a)*q
    E (3/4) 1 1=E (1/4) 1 1 ∧ E (3/4) 2 1-E (3/4) 1 2≠E (1/4) 2 1-E (1/4) 1 2 := by
  intro E
  have a : E (3/4) 1 1=E (1/4) 1 1 := by norm_num [E]
  refine ⟨a,?_⟩; intro eq
  have bad := ((moving_maximum_direction_readout 2 (by norm_num)).2.2 (3/4)
    (by constructor <;> norm_num) (1/4) (by constructor <;> norm_num)).mp ⟨a,eq⟩
  norm_num at bad
