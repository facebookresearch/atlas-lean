/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnknownDependenceSensorSaddle
import Mathlib.Tactic

open InformationTheory Finset Set

-- A positive chance of declaring class one in cell (0,1) cannot guarantee error 1/4.
example (f : Fin 2 → Fin 2 → ℝ) (fi : ∀ i j,f i j∈Icc (0:ℝ) 1) (override : 0<f 0 1) :
    let a : Fin 2 → ℝ := ![3/8,1/8]; let b : Fin 2 → ℝ := ![1/8,3/8]
    let c : Fin 2 → ℝ := ![5/16,3/16]; let d : Fin 2 → ℝ := ![3/16,5/16]
    let law := fun (U : Fin 2 → Fin 2 → ℝ) u v => (∀ i j,0≤U i j) ∧
      (∀ i,(∑ j,U i j)=u i) ∧ ∀ j,(∑ i,U i j)=v j
    ¬∀ U V,law U a c → law V b d → (∑ i,∑ j,(U i j*f i j+V i j*(1-f i j)))≤1/4 := by
  intro a b c d law cert; have e := (unknown_dependence_sensor_saddle a b c d
    (by intro i; fin_cases i <;> norm_num [a,b]) (by intro j; fin_cases j <;> norm_num [c,d])
    (by norm_num [a,c,Fin.sum_univ_succ]) (by norm_num [b,d,Fin.sum_univ_succ])
    (by norm_num [a,b,c,d,Fin.sum_univ_succ]) f fi).mp (by
      intro U V h k; convert cert U V h k using 1; norm_num [a,b,Fin.sum_univ_succ]) 0 1
  norm_num [a,b] at e; linarith only [e,override]
