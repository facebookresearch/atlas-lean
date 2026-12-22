/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SymmetricEntropyCentroid
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example :
    let p := fun (j i : Bool) => if j=i then (3/4:ℝ) else 1/4
    let J := fun q : Bool → ℝ => ∑ j,(1/2:ℝ)*(∑ i,(p j i-q i)*(log (p j i)-log (q i)))
    ∀ q : Bool → ℝ,(∀ i,0<q i) → (∑ i,q i)=1 →
      J (fun _ => 1/2) ≤ J q ∧ (J q=J (fun _ => 1/2) ↔ q=fun _ => 1/2) := by
  intro p J
  obtain ⟨c,x,ok,_,unique,best⟩ := symmetric_entropy_centroid (fun _ : Bool => (1/2:ℝ)) p
    (by norm_num) (by norm_num [Fintype.sum_bool])
    (by intro i j; dsimp only [p]; split_ifs <;> norm_num)
    (by intro i; cases i <;> norm_num [p,Fintype.sum_bool])
  let k := log (1/2)-1-(log (3/4)/2+log (1/4)/2)
  have eq := (unique k (fun _ => 1/2) ⟨by norm_num,by norm_num [Fintype.sum_bool]⟩ (by
    intro i; cases i <;> simp [k,p] <;> ring)).2
  intro q pq mass; have z := (best q ⟨pq,mass⟩).2; rw [←eq] at z; exact z
