/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ReversedBatchSumCalibration
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Two distinct positive parent histograms on the same three scores yield
-- exactly the same fairly reversed pair distribution at *all five bins*.
-- They are not reversals and the fairly reversed triple totals separate them.
example :
    let p : Fin 3 → ℚ := ![14/40,21/40,5/40]
    let q : Fin 3 → ℚ := ![11/40,19/40,10/40]
    let hit := fun (v : Fin 3 → ℚ) (k : ℕ) => ∑ i,∑ j,
      v i*v j*((if i.val+j.val=k then 1 else 0)+(if 4-(i.val+j.val)=k then 1 else 0))/2
    let endpoint := fun (v : Fin 3 → ℚ) => ((v 0)^3+(v 2)^3)/2
    (∑ i,p i)=1 ∧ (∑ i,q i)=1 ∧ p 1≠q 1 ∧
      (∀ i : Fin 5,hit p i.val=hit q i.val) ∧ endpoint q<endpoint p := by
  intro p q hit endpoint; refine ⟨?_,?_,?_,?_,?_⟩
  · norm_num [p,Fin.sum_univ_succ]
  · norm_num [q,Fin.sum_univ_succ]
  · norm_num [p,q]
  · intro i; fin_cases i <;> norm_num [hit,p,q,Fin.sum_univ_succ]
  · norm_num [endpoint,p,q]
