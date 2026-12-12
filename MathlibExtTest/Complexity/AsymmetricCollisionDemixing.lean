/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AsymmetricCollisionDemixing
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let x : Fin 3 → ℝ := ![1/2,1/3,1/6]; let y := fun _ : Fin 3 => (1/3:ℝ)
    let f := fun i : Fin 3 => if i=0 then (1:ℝ) else 0
    let g := fun i : Fin 3 => if i=2 then (1:ℝ) else 0
    ∀ (h k : ℝ) (p q : Fin 3 → ℝ), 0<h → 0<k → h≠k → (∑ i,p i)=1 → (∑ i,q i)=1 →
      (∀ i,0≤p i ∧ 0≤q i ∧ p i=x i+h*(x i-y i) ∧ q i=y i-k*(x i-y i)) →
      (∑ i,f i*p i*q i)=7/72 → (∑ i,g i*p i*q i)=1/24 → h=1/2 ∧ k=1 := by
  intro x y f g h k p q ph pk ne sp sq laws r s
  have v := asymmetric_collision_demixing x y f g (by norm_num [x,Fin.sum_univ_succ])
    (by norm_num [y,Fin.sum_univ_succ]) (7/72) (1/24) (by norm_num [x,y,f,g,Fin.sum_univ_succ])
  obtain ⟨a,b,_,_⟩ := v.2 h k p q ⟨ph,pk,ne,sp,sq,laws,r,s⟩
  norm_num [x,y,f,g,Fin.sum_univ_succ,Real.sqrt_div] at a b; exact ⟨a,b⟩
