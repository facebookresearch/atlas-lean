/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FoldedVariancePhasePath
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let p := (![1/2,1/12,5/12] : Fin 3 → ℚ)
    let u := (![3/8,13/240,29/120] : Fin 3 → ℚ); let v := (![3/8,13/240,3/40] : Fin 3 → ℚ)
    let window := fun (x : Fin 3 → ℚ) (k : Fin 3) =>
      let E := fun (f : ℚ → ℚ) => (∑ j,if j≤k then x j*f (j.val+1)+(p j-x j)*f (-(j.val+1:ℚ)) else 0)/
        (∑ j,if j≤k then p j else 0)
      E (fun t => t^2)-(E id)^2
    (∀ k,window u k=window v k) ∧ u 2≠v 2 ∧ u 0≠p 0-v 0 := by
  intro p u v window; refine ⟨?_,by norm_num [u,v],by norm_num [p,u,v]⟩
  intro k; fin_cases k <;> norm_num [window,p,u,v,Fin.sum_univ_three]
