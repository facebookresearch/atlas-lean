/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BipartiteFourierMassAliases
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (u : Bool → ℝ) (v : Unit → ℝ) (pu : ∀ i,0<u i) (pv : ∀ j,0<v j)
    (s : (∑ i, u i) + (∑ j, v j) = 1) (d : ∀ i, 1/u i+1/v ()=6) :
    (u false=1/4 ∧ v ()=1/2) ∨ (u false=1/3 ∧ v ()=1/3) := by
  let p := fun _ : Bool => (1/4:ℝ); let q := fun _ : Unit => (1/2:ℝ)
  obtain ⟨t,_,_,_,_,_,all⟩ := bipartite_fourier_mass_aliases p q false () (by simp [p])
    (by simp [q]) (by simp [p]) (by simp [q]) (by norm_num [p,q,Fintype.sum_bool])
  have flat : ∀ i,0<(fun _ : Bool => (1/3:ℝ)) i := by norm_num
  have alt := (all (fun _ => 1/3) (fun _ => 1/3) flat (by norm_num)
    (by norm_num [Fintype.sum_bool])).mp (by funext i j; norm_num [p,q])
  rcases alt with ⟨z,_⟩|⟨a,b⟩
  · have z' := congrFun z false; norm_num [p] at z'
  · have obs := (all u v pu pv s).mp (by
      funext i j; cases j; norm_num [p,q]; simpa only [one_div] using d i)
    rcases obs with ⟨l,r⟩|⟨l,r⟩
    · exact Or.inl ⟨congrFun l false,congrFun r ()⟩
    · exact Or.inr ⟨congrFun (l.trans a.symm) false,congrFun (r.trans b.symm) ()⟩
