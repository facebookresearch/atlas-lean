/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FourListUnseenCorner
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let v : Fin 3 → ℝ := ![3/8,3/8,1/8]; let u : Fin 3 → ℝ := ![1/8,1/8,3/8]
    let S := fun i j => (v i*v j+u i*u j)/2/(59/64)
    let M := fun i j => S 1 i*S 2 j-S 1 j*S 2 i
    ∀ x : ℝ,x*M 1 2-S 0 1*M 0 2+S 0 2*M 0 1=0 ↔ x=5/59 := by
  intro v u S M x
  have h := four_list_unseen_corner (1/2) (by constructor <;> norm_num)
    (1/4) (1/2) (1/4) (1/2) (3/4) (1/2) (3/4) (1/2)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num) (by norm_num)
  have eq := h.2.2.2.2.2 x; norm_num [S,M,v,u] at eq ⊢; exact eq
