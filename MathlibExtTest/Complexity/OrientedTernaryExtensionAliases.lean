/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OrientedTernaryExtensionAliases
import Mathlib.Tactic

-- Enumerate all 27 three-letter words and both directions; append j copies of
-- the terminal letter. These two positive ternary laws have different middle
-- masses but agree through two extensions, without reusing the inverse theorem.
open Finset
open scoped BigOperators
example :
    let row := fun (p : Fin 3 → ℝ) (up : ℝ) (j : ℕ) =>
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        p a*p b*p c*(p c)^j*
          ((if a<b ∧ b<c then up else 0)+(if c<b ∧ b<a then 1-up else 0))
    let f := row ![2/13,2/13,9/13] (1/7)
    let g := row ![1/13,6/13,6/13] (2/5)
    f 0=g 0 ∧ f 0>0 ∧ f 1/f 0=g 1/g 0 ∧ f 2/f 0=g 2/g 0 ∧ f 3/f 0≠g 3/g 0 := by
  norm_num [Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ]
