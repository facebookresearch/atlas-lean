/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CollisionOrderChannels
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (p : Fin 3 → ℝ) (nn : ∀ i,0≤p i) (norm : (∑ i,p i)=1) :
    let K : Fin 3 → Fin 3 → ℝ := ![![1/2,1/3,1/6],![1/6,1/2,1/3],![1/3,1/6,1/2]]
    (∑ y,(∑ i,p i*K i y)^2)=11/36+(∑ i,(p i)^2)/12 := by
  intro K; have z := (collision_order_channels (0:Fin 3) 1 (by decide) K).2
    (by intro i; fin_cases i <;> norm_num [K,Fin.sum_univ_succ])
    (by intro i j ne; fin_cases i <;> fin_cases j <;> simp_all [K,Fin.sum_univ_succ] <;> norm_num) p ⟨nn,norm⟩
  have main : (∑ y,(∑ i,p i*K i y)^2)=11/36+(1/12)*(∑ i,(p i)^2) := by
    convert z using 1; norm_num [K,Fin.sum_univ_succ]
  linarith only [main]
