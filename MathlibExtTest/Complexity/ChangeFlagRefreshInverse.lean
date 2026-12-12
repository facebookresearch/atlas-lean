/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ChangeFlagRefreshInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (p : Fin 3 → ℝ) (pp : ∀ i,0<p i) (total : ∑ i,p i=1) (ne : p 0≠p 1) (s : ℝ) (ps : 0<s) :
    let K := fun i j : Fin 3 => (if i=j then 1-s else 0)+s*p j
    let u := fun i => ∑ j∈univ.erase i,K i j
    let m := ∑ i,p i*u i; let j := ∑ i,∑ l∈univ.erase i,p l*K l i*u i
    let h := ∑ i,∑ l∈univ.erase i,p l*K l i*(∑ k,K i k*u k)
    m=11/36 → j=7/72 → h=247/2592 → s=1/2 ∧ p 0*p 1*p 2=1/36 := by
  intro K u m j h a b c
  let r := 1-(h-m^2)/(j-m^2); let S := 1-m/r; let T := j/r^2-1+2*S
  obtain ⟨_,rate,poly⟩ := change_flag_refresh_inverse p pp total 0 1 ne s ps
  have val : r=1/2 := by dsimp only [r]; rw [a,b,c]; norm_num
  have v := poly 0; change (∏ i,((0:ℝ)-p i))=_ at v
  change _=(0:ℝ)^3-0^2+(1-S)/2*0-(1-3*S+2*T)/6 at v
  dsimp only [S,T] at v; rw [val,a,b] at v; norm_num [Fin.prod_univ_succ] at v
  exact ⟨rate.symm.trans val,by linarith only [v]⟩
