/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.EndpointTieGapResonance
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- The two six-site rosters agree on all raw outside-shell pair and
-- signed third-witness counts despite redistributing their middle
-- six tickets. A smaller gap, which was not surveyed, separates them.
example :
    let raw := fun (w : Fin 6 → ℤ) d => (∑ i,∑ j,if i.val+d=j.val then w i*w j else 0,
      ∑ i,∑ j,∑ t,if i.val+d=j.val then w i*w j*w t*((if t=i then 1 else 0)-
        (if t=j then 1 else 0)) else 0)
    let a : Fin 6 → ℤ := ![6,1,2,4,2,6]; let b : Fin 6 → ℤ := ![6,1,3,3,2,6]
    (∀ d : Fin 3,raw a (3+d.val)=raw b (3+d.val)) ∧ raw a 1≠raw b 1 := by
  intro raw a b; constructor
  · intro d; fin_cases d <;> decide
  · decide
