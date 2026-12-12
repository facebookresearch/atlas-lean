/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnknownSingletonExposures
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example (S T : ℝ) (q : Fin 3 → ℝ) (pq : ∀ i,0<q i) (norm : ∑ i,q i=1) (ord : S<T) :
    let p : Fin 3 → ℝ := ![1/6,1/3,1/2]
    let Y := fun (x : Fin 3 → ℝ) u i => x i*exp (-u*x i)/(∑ j,x j*exp (-u*x j))
    Y q S=Y p 2 → Y q T=Y p 4 → (q 0=1/6 ∧ q 1=1/3 ∧ q 2=1/2 ∧ S=2 ∧ T=4) := by
  intro p Y h k
  have z := ((unknown_singleton_exposures p 0 1 2 (by intro i; fin_cases i <;> norm_num [p])
    (by norm_num [p,Fin.sum_univ_succ]) (by norm_num [p]) (by norm_num [p])
    2 4 (by norm_num)) q pq norm S T ord).mp ⟨h,k⟩
  rw [z.1]; exact ⟨rfl,rfl,rfl,z.2⟩
