/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AntitheticCohortKinkAudit
import Mathlib.Tactic

-- A three-class hand-counted threshold experiment. In a reversed pair
-- the joint event is exactly t-cut counts when t exceeds the cut. In a
-- private pair it is t*(8-cut) ordered pairs out of 64. The two panels
-- give identical single frequencies at all nine grid positions, but not
-- identical independently repeated-in-class frequencies.
example :
    let joint := fun (r : ℚ) (t e : ℕ) => (1-r)*(t*(8-e):ℕ)/64+r*(t-e:ℕ)/8
    let read := fun (w r : Fin 3 → ℚ) (t n : ℕ) => ∑ i,w i*(joint (r i) t (![2,4,6] i))^n
    let f := read ![1/4,1/2,1/4] ![1/3,1/6,1/3]; let g := read ![1/3,1/3,1/3] ![1/4,1/4,1/4]
    (∀ k : Fin 9,f k.val 1=g k.val 1) ∧ f 2 2≠g 2 2 := by
  intro joint read f g; constructor
  · intro k; fin_cases k <;> norm_num [f,g,read,joint,Fin.sum_univ_succ]
  · norm_num [f,g,read,joint,Fin.sum_univ_succ]
