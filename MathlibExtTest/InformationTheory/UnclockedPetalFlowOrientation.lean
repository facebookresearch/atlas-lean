/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnclockedPetalFlowOrientation
import Mathlib.Tactic

open InformationTheory Finset

-- A lazy symmetric five-state reference leaves a real swap ambiguity at step fraction 2/3.
example : let S := fun i j : Fin 5 => if i=j then (3/5:ℝ) else 1/10
    let J := fun a b : ℝ => (![![0,a,-a,b,-b],![-a,0,a,0,0],![a,-a,0,0,0],
      ![-b,0,0,0,b],![b,0,0,-b,0]] : Fin 5 → Fin 5 → ℝ)
    let O := fun a b (i j : Fin 5) => let K := fun s t => S s t+J a b s t
      (1-2/3)*(K i j+K j i)/2+(2/3)*((∑ k,K i k*K k j)+(∑ k,K j k*K k i))/2
    let R := fun a b => (O a b 1 3,O a b 1 4,O a b 0 0)
    ∃ U V : ℝ,0<U ∧ 0<V ∧ U≠1/50 ∧ R U V=R (1/50) (1/25) := by
  intro S J O R
  exact (unclocked_petal_flow_orientation S (by intro i j; simp [S,eq_comm])
    (2/3) (2/3) (1/50) (1/25) (1/50) (1/25) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [S,Fin.sum_univ_succ])).2
