/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OmittedClassCollisionOrder
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Uniform tickets: six copies of each of the two heavy names and one
-- of each of the nine others. Omit one named color, then draw from
-- the remaining tickets with replacement. Count *raw* accepted and
-- unanimous outcomes separately before comparing the conditional odds.
example :
    let w := fun j : Fin 11 => if j.val<2 then 6 else (1:ℕ)
    let all := fun (i : Fin 11) => ∑ j,if i=j then 0 else w j
    let wins := fun (i : Fin 11) k => ∑ j,if i=j then 0 else (w j)^k
    all 0=15 ∧ all 2=20 ∧ wins 0 2*(all 2)^2=wins 2 2*(all 0)^2 ∧
      wins 2 3*(all 0)^3<wins 0 3*(all 2)^3 := by decide
